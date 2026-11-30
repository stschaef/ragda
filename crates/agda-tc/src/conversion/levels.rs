//! `Agda.TypeChecking.Level` plus `Conversion.hs`'s `compareLevel` /
//! `leqLevel` / `equalLevel`.
//!
//! A level is `Max n [Plus k₁ a₁, …]`, i.e. a maximum of a closed part and a
//! list of atoms-with-offsets.  Two things live here:
//!
//! * the **canonicalising smart constructor** [`level_max`], which is what
//!   makes `TermId` equality a sound test for level equality on the persistent
//!   tier (the arena's hash-consing does the rest);
//! * the three comparison entry points, ported case for case from
//!   `Conversion.hs`.
//!
//! # Deviation from the Haskell original
//!
//! Upstream's closed part is an `Integer`; [`Level::constant`] is a `u32`, as
//! `syntax_internal` already decided.  Every arithmetic operation here is
//! therefore saturating or checked: `levelSuc` on `u32::MAX` saturates rather
//! than wrapping, because a wrapped level would be a *wrong answer* rather than
//! an overflow.

use crate::conversion::{CompareAs, CompareDirection};
use crate::monad::base::{pattern_violation, Comparison, TCErr, Tc, TCM};
use crate::syntax_internal::{
    Blocker, Level, LevelId, PlusLevel, Sort, Term, TermId, Tier, Univ,
};
use smallvec::SmallVec;

/* -------------------------------------------------------------------------- */
/* Views                                                                      */
/* -------------------------------------------------------------------------- */

/// `Level' Term`, decoded out of the arena.
///
/// Owned rather than a slice handle because every operation here rebuilds the
/// summand list, and a `PlusSlice` is only meaningful relative to one tier.
#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub struct LevelView {
    pub constant: u32,
    /// Sorted by atom, with no duplicate atoms.  [`level_max`] is the only
    /// thing that establishes that, and every consumer relies on it.
    pub plus: SmallVec<[PlusLevel; 4]>,
}

impl LevelView {
    /// `ClosedLevel n`.
    #[must_use]
    pub fn closed(n: u32) -> LevelView {
        LevelView {
            constant: n,
            plus: SmallVec::new(),
        }
    }

    /// Is this `ClosedLevel n` for some `n`?
    #[must_use]
    pub fn as_closed(&self) -> Option<u32> {
        if self.plus.is_empty() {
            Some(self.constant)
        } else {
            None
        }
    }

    /// `levelLowerBound`: the biggest constant `n` with `n <= l`.
    #[must_use]
    pub fn lower_bound(&self) -> u32 {
        self.plus
            .iter()
            .map(|p| p.n)
            .fold(self.constant, std::cmp::max)
    }

    /// `levelMaxView`: the list of `SingleLevel`s.  A level is never empty:
    /// `Max n []` is the single closed level `n`.
    #[must_use]
    pub fn max_view(&self) -> Vec<Single> {
        if self.plus.is_empty() {
            return vec![Single::Closed(self.constant)];
        }
        let mut out: Vec<Single> = Vec::with_capacity(self.plus.len() + 1);
        if self.constant != 0 {
            out.push(Single::Closed(self.constant));
        }
        out.extend(self.plus.iter().copied().map(Single::Plus));
        out
    }
}

/// `SingleLevel`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Single {
    Closed(u32),
    Plus(PlusLevel),
}

impl Single {
    /// `unSingleLevel`.
    #[must_use]
    pub fn un_single(self) -> LevelView {
        match self {
            Single::Closed(n) => LevelView::closed(n),
            Single::Plus(p) => LevelView {
                constant: 0,
                plus: SmallVec::from_slice(&[p]),
            },
        }
    }
    #[must_use]
    pub fn offset(self) -> u32 {
        match self {
            Single::Closed(n) => n,
            Single::Plus(p) => p.n,
        }
    }
    #[must_use]
    pub fn atom(self) -> Option<TermId> {
        match self {
            Single::Closed(_) => None,
            Single::Plus(p) => Some(p.atom),
        }
    }
}

/// `unSingleLevels`: the maximum of a list of single levels.
pub fn un_singles(
    terms: &mut crate::syntax_internal::Terms,
    tier: Tier,
    ls: &[Single],
) -> LevelView {
    let n = ls
        .iter()
        .filter_map(|s| match s {
            Single::Closed(m) => Some(*m),
            Single::Plus(_) => None,
        })
        .fold(0u32, std::cmp::max);
    let ps: Vec<PlusLevel> = ls
        .iter()
        .filter_map(|s| match s {
            Single::Plus(p) => Some(*p),
            Single::Closed(_) => None,
        })
        .collect();
    level_max_view(terms, tier, n, &ps)
}

/// Decode a [`LevelId`] out of the arena.
pub fn view(terms: &crate::syntax_internal::Terms, l: LevelId) -> LevelView {
    let lv: Level = terms.level(l);
    LevelView {
        constant: lv.constant,
        plus: SmallVec::from_slice(terms.level_plus(l)),
    }
}

/* -------------------------------------------------------------------------- */
/* The canonicalising constructor                                             */
/* -------------------------------------------------------------------------- */

/// `levelMax n as`, as a [`LevelView`].
///
/// Three steps, exactly upstream's:
///
/// 1. flatten a summand whose atom is itself a `Level` node;
/// 2. keep only the largest offset per atom, and order the result;
/// 3. drop the closed part if some summand already subsumes it.
///
/// Step 2 is what makes the result canonical, and therefore what makes
/// `LevelId` equality a *complete* test for level equality among summands that
/// are themselves canonical.  Upstream gets this from `Map.fromListWith max`.
pub fn level_max_view(
    terms: &mut crate::syntax_internal::Terms,
    _tier: Tier,
    n0: u32,
    as0: &[PlusLevel],
) -> LevelView {
    // Step 1: flatten.  `expandTm (Level l) = expandLevel l`.
    let mut n = n0;
    let mut flat: Vec<PlusLevel> = Vec::with_capacity(as0.len());
    let mut work: Vec<PlusLevel> = as0.to_vec();
    // The nesting a `Level` atom can have is bounded by the term's own depth,
    // and the loop is iterative so that a pathological nesting cannot smash
    // the Rust stack.
    while let Some(p) = work.pop() {
        match terms.view(p.atom) {
            Term::Level(inner) => {
                let iv = terms.level(inner);
                n = std::cmp::max(n, iv.constant.saturating_add(p.n));
                let ps: Vec<PlusLevel> = terms.level_plus(inner).to_vec();
                for q in ps {
                    work.push(PlusLevel {
                        n: q.n.saturating_add(p.n),
                        atom: q.atom,
                    });
                }
            }
            _ => flat.push(p),
        }
    }
    // Step 2: one entry per atom, taking the largest offset, ordered —
    // `MapS.fromListWith max`, keyed by upstream's `Ord Term`
    // (`syntax_internal::ord`), not by `TermId`: see that module for the
    // warm/cold split id order caused.
    let mut out: SmallVec<[PlusLevel; 4]> = SmallVec::from_vec(flat);
    // `compare_term` is an `&Terms` reader: force what it will walk (an
    // atom from a whnf or a substitution can be lazy; O(1) when not).
    for p in out.iter() {
        terms.force_deep(p.atom);
    }
    crate::syntax_internal::ord::sort_merge_summands(terms, &mut out);
    // Step 3: the closed part is redundant if a summand already reaches it.
    let greatest = out.iter().map(|p| p.n).fold(0u32, std::cmp::max);
    if n <= greatest {
        n = 0;
    }
    LevelView {
        constant: n,
        plus: out,
    }
}

/// Allocate a canonicalised level.
pub fn level_max(
    terms: &mut crate::syntax_internal::Terms,
    tier: Tier,
    n: u32,
    ps: &[PlusLevel],
) -> LevelId {
    let v = level_max_view(terms, tier, n, ps);
    terms.max_level(tier, v.constant, &v.plus)
}

/// Allocate a [`LevelView`].
pub fn alloc(
    terms: &mut crate::syntax_internal::Terms,
    tier: Tier,
    v: &LevelView,
) -> LevelId {
    terms.max_level(tier, v.constant, &v.plus)
}

/// `levelLub`: `a ⊔ b`.
pub fn level_lub(
    terms: &mut crate::syntax_internal::Terms,
    tier: Tier,
    a: &LevelView,
    b: &LevelView,
) -> LevelView {
    let mut ps: Vec<PlusLevel> = a.plus.to_vec();
    ps.extend_from_slice(&b.plus);
    level_max_view(terms, tier, std::cmp::max(a.constant, b.constant), &ps)
}

/// `levelSuc`: `l + 1`.  Saturating, see the module header.
#[must_use]
pub fn level_suc(a: &LevelView) -> LevelView {
    level_plus(a, 1)
}

/// `levelPlus n l`.
#[must_use]
pub fn level_plus(a: &LevelView, k: u32) -> LevelView {
    LevelView {
        constant: a.constant.saturating_add(k),
        plus: a
            .plus
            .iter()
            .map(|p| PlusLevel {
                n: p.n.saturating_add(k),
                atom: p.atom,
            })
            .collect(),
    }
}

/// `subLevel n l`: the `l'` with `l = n + l'`, if there is one.
#[must_use]
pub fn sub_level(k: u32, a: &LevelView) -> Option<LevelView> {
    let constant = if a.constant == 0 && !a.plus.is_empty() {
        0
    } else {
        a.constant.checked_sub(k)?
    };
    let mut plus: SmallVec<[PlusLevel; 4]> = SmallVec::new();
    for p in &a.plus {
        plus.push(PlusLevel {
            n: p.n.checked_sub(k)?,
            atom: p.atom,
        });
    }
    Some(LevelView { constant, plus })
}

/// `levelMaxDiff a b`: the `a'` with `a = a' ⊔ b`, if the summand lists line
/// up (`TypeChecking/Level.hs:204`).  Both arguments must be canonical.
///
/// `diffP` case for case: atoms are compared with upstream's `Eq Term`
/// ([`same_atom`]), and an atom of `a` that is not `b`'s next one is kept and
/// the walk goes on, exactly as upstream's `otherwise` arm — the port no longer
/// leans on the two lists being sorted by the same key to bail out early.
#[must_use]
pub fn level_max_diff(
    terms: &crate::syntax_internal::Terms,
    a: &LevelView,
    b: &LevelView,
) -> Option<LevelView> {
    let constant = if a.constant == b.constant {
        0
    } else if a.constant > b.constant {
        a.constant
    } else {
        return None;
    };
    let mut plus: SmallVec<[PlusLevel; 4]> = SmallVec::new();
    let (mut i, mut j) = (0usize, 0usize);
    while i < a.plus.len() && j < b.plus.len() {
        let (p, q) = (a.plus[i], b.plus[j]);
        if same_atom(terms, p.atom, q.atom) {
            if p.n > q.n {
                plus.push(p);
            } else if p.n < q.n {
                return None;
            }
            i += 1;
            j += 1;
        } else {
            plus.push(p);
            i += 1;
        }
    }
    if j < b.plus.len() {
        return None;
    }
    plus.extend_from_slice(&a.plus[i..]);
    Some(LevelView { constant, plus })
}

/// `levelTm`: the term denoting a level, collapsing `Max 0 [Plus 0 t]` to `t`.
pub fn level_tm(
    terms: &mut crate::syntax_internal::Terms,
    tier: Tier,
    v: &LevelView,
) -> TermId {
    if v.constant == 0 && v.plus.len() == 1 && v.plus[0].n == 0 {
        return v.plus[0].atom;
    }
    let l = alloc(terms, tier, v);
    terms.level_term(tier, l)
}

/// `unLevel`: strip a `Level (Max 0 [Plus 0 t])` wrapper.
///
/// `compareAtom` runs this on both sides so that a level-valued meta is seen as
/// a `MetaV` rather than as a `Level` node wrapping one.
pub fn un_level(terms: &crate::syntax_internal::Terms, t: TermId) -> TermId {
    if let Term::Level(l) = terms.term(t) {
        let lv = terms.level(l);
        let ps = terms.level_plus(l);
        if lv.constant == 0 && ps.len() == 1 && ps[0].n == 0 {
            return ps[0].atom;
        }
    }
    t
}

/// `levelView`: reduce a term to weak head normal form and read it as a level.
///
/// ```haskell
/// levelView' a = do
///   lzero <- fromMaybe __IMPOSSIBLE__ <$> getBuiltinName' builtinLevelZero
///   lsuc  <- fromMaybe __IMPOSSIBLE__ <$> getBuiltinName' builtinLevelSuc
///   lmax  <- fromMaybe __IMPOSSIBLE__ <$> getBuiltinName' builtinLevelMax
///   let view a = do
///         ba <- reduceB a
///         case ignoreBlocking ba of
///           Level l -> return l
///           Def s [Apply arg]              | s == lsuc  -> levelSuc <$> view (unArg arg)
///           Def z []                       | z == lzero -> return $ ClosedLevel 0
///           Def m [Apply arg1, Apply arg2] | m == lmax  -> levelLub <$> view arg1 <*> view arg2
///           l -> return $ atomicLevel l
///   view a
/// ```
///
/// The three `Def` arms are **not** delegated to the primitives' own reduction
/// rules: `levelView'` decodes them itself, and has to, because it is the
/// entry point `checkLevel` and `equalLevel` use and neither reduces a level
/// argument any further.  Leaving them out made `_⊔_ a b` an *opaque atom*, so
/// `Set (a ⊔ b)` and `Set (b ⊔ a)` compared as two distinct one-atom levels and
/// even `Set (a ⊔ a)` did not match `Set a` — `[UnequalTypes]`, the bucket this
/// change is aimed at.  The canonicalisation that makes `a ⊔ b` and `b ⊔ a` the
/// *same* level lives in [`level_max_view`], and it only ever sees the summands
/// this view hands it.
///
/// Unbound builtins are simply not matched, which reproduces the pre-builtin
/// behaviour exactly (everything but a `Level` node is an atom).  Upstream's
/// `fromMaybe __IMPOSSIBLE__` cannot be ported literally: this port reaches
/// `level_view` from the front end before any `BUILTIN` pragma has run.
pub fn level_view(tc: &mut Tc<'_>, t: TermId) -> TCM<LevelView> {
    let kit = crate::monad::builtin::builtin_level_kit(tc.st);
    level_view_go(tc, kit, t)
}

fn level_view_go(
    tc: &mut Tc<'_>,
    kit: Option<crate::monad::builtin::LevelKit>,
    t: TermId,
) -> TCM<LevelView> {
    // `levelView'`'s `reduceB a` (`Level.hs:153`): a term reduction, so a
    // declined unfolding here is upstream's own under `onlyReduceTypes`.
    let t = crate::conversion::whnf_term_site(tc, true, t)?.ignore();
    if let Term::Level(l) = tc.st.terms.view(t) {
        return Ok(view(&tc.st.terms, l));
    }
    let Some(kit) = kit else {
        // Anything else is an atom, which is upstream's `atomicLevel`.  Note
        // that a `Sort` node is *not* unwrapped here: `Sort (Type l)` is a
        // sort, not the level `l`.
        return Ok(atomic(t));
    };
    let Term::Def(f, _) = tc.st.terms.view(t) else {
        return Ok(atomic(t));
    };
    // Only `Apply` elims count: a projection in the spine is not one of the
    // three shapes upstream matches, so such a term stays an atom.
    let args: Option<Vec<TermId>> = tc
        .st
        .terms
        .spine(t)
        .iter()
        .map(|e| match e {
            crate::syntax_internal::Elim::Apply(_, u) => Some(*u),
            crate::syntax_internal::Elim::Proj(..) => None,
            crate::syntax_internal::Elim::IApply(..) => None,
        })
        .collect();
    let Some(args) = args else {
        return Ok(atomic(t));
    };
    // The recursion is on the *spine depth* of a level expression, which is
    // user-controlled, so it goes through the same depth guard the rest of
    // `conversion` uses rather than trusting the Rust stack.
    match (args.len(), f) {
        (0, z) if z == kit.zero_name => Ok(LevelView {
            constant: 0,
            plus: SmallVec::new(),
        }),
        (1, s) if s == kit.suc_name => {
            let a = crate::conversion::deeper(tc, "levelView", |tc| {
                level_view_go(tc, Some(kit), args[0])
            })?;
            Ok(level_suc(&a))
        }
        (2, m) if m == kit.max_name => {
            let (a, b) = crate::conversion::deeper(tc, "levelView", |tc| {
                let a = level_view_go(tc, Some(kit), args[0])?;
                let b = level_view_go(tc, Some(kit), args[1])?;
                Ok((a, b))
            })?;
            Ok(level_lub(&mut tc.st.terms, Tier::Scratch, &a, &b))
        }
        _ => Ok(atomic(t)),
    }
}

/// `atomicLevel t = Max 0 [Plus 0 t]`.
#[must_use]
pub fn atomic(t: TermId) -> LevelView {
    LevelView {
        constant: 0,
        plus: SmallVec::from_slice(&[PlusLevel { n: 0, atom: t }]),
    }
}

/* -------------------------------------------------------------------------- */
/* Levels in a normal form (display)                                          */
/* -------------------------------------------------------------------------- */

/// What upstream's `normalise'`/`simplify'` do to a level, for a term whose
/// `normalise`/`simplify` this port has already run: `instance Normalise
/// Level` (`Reduce.hs:1403`, `normalise' (Max m as) = levelMax m <$>
/// normalise' as`), `instance Normalise Sort`'s `Univ u s -> Univ u <$>
/// normalise' s` (`Reduce.hs:1367`) and `Level l -> levelTm <$> normalise' l`
/// (`Reduce.hs:1392`), and the same three for `simplify'` (`Reduce.hs:1183,
/// 1205, 1215`).
///
/// Upstream gets the decoding of `lzero`/`lsuc`/`_⊔_` from reduction: the
/// three are `BuiltinPrim`s (`Rules/Builtin.hs:328`) whose implementations
/// (`Primitive.hs:664` `mkPrimLevelZero` and its siblings) return `Level`
/// nodes, which `levelMax` then flattens.  This port's reducer has no
/// evaluator for them (see [`normalise_level`]), so `Set i` with `i :=
/// lzero` — `Type lzero` for `Type i = Set i` — normalised to `Set lzero`
/// where agda prints `Set` (`test/interaction/Issue3000`).  This decodes them
/// here, as `levelView'` (`Level.hs:146`) does.
///
/// Only a `Sort (Univ u l)` term, a `Level` term and a term headed by `_⊔_`
/// are touched; anything else is returned as it is.  Used
/// only by the display variants of `normalise`/`simplify`
/// ([`crate::reduce::normalise_display`]); type checking never sees it.
///
/// Deviation: an atom is normalised (simplified) by the plain reducer, which
/// does not descend into sorts or levels, so a sort nested *inside* a level
/// atom is not decoded.
pub fn display_level_term(tc: &mut Tc<'_>, t: TermId, simplify: bool) -> TCM<TermId> {
    let Some(kit) = crate::monad::builtin::builtin_level_kit(tc.st) else {
        return Ok(t);
    };
    match tc.st.terms.view(t) {
        Term::Sort(s) => {
            let Sort::Univ(u, l) = tc.st.terms.view_sort(s) else {
                return Ok(t);
            };
            let lv = view(&tc.st.terms, l);
            let nv = display_level(tc, kit, &lv, simplify)?;
            if nv == lv {
                return Ok(t);
            }
            let l2 = alloc(&mut tc.st.terms, Tier::Scratch, &nv);
            let s2 = tc.st.terms.univ_sort(Tier::Scratch, u, l2);
            Ok(tc.st.terms.sort_term(Tier::Scratch, s2))
        }
        Term::Level(l) => {
            let lv = view(&tc.st.terms, l);
            let nv = display_level(tc, kit, &lv, simplify)?;
            Ok(level_tm(&mut tc.st.terms, Tier::Scratch, &nv))
        }
        // In term position only `_⊔_` is decoded.  `lzero` and `lsuc l`
        // decode to a `Level` node that reifies back to the same text
        // (`reallyUnLevelView`), so decoding them changes no output — but it
        // does stop a display form whose argument was written `lzero` from
        // matching (`test/interaction/Issue564`: `M.a zero` shown as `a`).
        Term::Def(f, _) if f == kit.max_name => {
            let nv = display_level(tc, kit, &atomic(t), simplify)?;
            Ok(level_tm(&mut tc.st.terms, Tier::Scratch, &nv))
        }
        _ => Ok(t),
    }
}

/// The worklist behind [`display_level_term`]: normalise (simplify) every
/// summand's atom, decode a `Level` node or a builtin-headed atom into new
/// summands, keep anything else, and canonicalise with `levelMax`.
fn display_level(
    tc: &mut Tc<'_>,
    kit: crate::monad::builtin::LevelKit,
    a: &LevelView,
    simplify: bool,
) -> TCM<LevelView> {
    let mut constant = a.constant;
    let mut out: Vec<PlusLevel> = Vec::with_capacity(a.plus.len());
    let mut work: Vec<PlusLevel> = a.plus.iter().rev().copied().collect();
    let mut budget: u32 = 100_000;
    while let Some(p) = work.pop() {
        budget = budget.saturating_sub(1);
        if budget == 0 {
            return Err(TCErr::NotImplemented(
                "a level whose normal form did not settle (display_level)",
            ));
        }
        let atom = if simplify {
            crate::reduce::simplify(tc, p.atom)?
        } else {
            crate::reduce::normalise(tc, p.atom)?
        };
        let atom = tc.st.terms.promote(atom).get();
        if let Term::Level(l) = tc.st.terms.view(atom) {
            let lv = view(&tc.st.terms, l);
            constant = std::cmp::max(constant, lv.constant.saturating_add(p.n));
            for q in lv.plus.iter().rev() {
                work.push(PlusLevel {
                    n: q.n.saturating_add(p.n),
                    atom: q.atom,
                });
            }
            continue;
        }
        let decoded = match tc.st.terms.view(atom) {
            Term::Def(f, _) => {
                let es = tc.st.terms.spine(atom);
                let args: Option<SmallVec<[TermId; 2]>> = es
                    .iter()
                    .map(|e| match e {
                        crate::syntax_internal::Elim::Apply(_, u) => Some(*u),
                        _ => None,
                    })
                    .collect();
                match args {
                    Some(args) if args.is_empty() && f == kit.zero_name => {
                        constant = std::cmp::max(constant, p.n);
                        true
                    }
                    Some(args) if args.len() == 1 && f == kit.suc_name => {
                        work.push(PlusLevel {
                            n: p.n.saturating_add(1),
                            atom: args[0],
                        });
                        true
                    }
                    Some(args) if args.len() == 2 && f == kit.max_name => {
                        work.push(PlusLevel { n: p.n, atom: args[1] });
                        work.push(PlusLevel { n: p.n, atom: args[0] });
                        true
                    }
                    _ => false,
                }
            }
            _ => false,
        };
        if !decoded {
            out.push(PlusLevel { n: p.n, atom });
        }
    }
    Ok(level_max_view(&mut tc.st.terms, Tier::Scratch, constant, &out))
}

/* -------------------------------------------------------------------------- */
/* Comparison                                                                 */
/* -------------------------------------------------------------------------- */

/// `compareLevel`.
pub fn compare_level(
    tc: &mut Tc<'_>,
    cmp: Comparison,
    a: &LevelView,
    b: &LevelView,
) -> TCM<()> {
    match cmp {
        Comparison::CmpLeq => leq_level(tc, a, b),
        Comparison::CmpEq => equal_level(tc, a, b),
    }
}

/// Normalise every atom of a level, **canonicalise it**, and recanonicalise
/// the level.
///
/// `leqLevel`/`equalLevel` both start with `normalise (a, b)`, and they must:
/// the syntactic tests below (`subsumes`, `levelMaxDiff`, the neutral/closed
/// case) compare *atoms*, and on the persistent tier two atoms are equal iff
/// their ids are, which only holds once both are in normal form.
///
/// # Why the atoms are promoted
///
/// "On the persistent tier two atoms are equal iff their ids are" is the whole
/// argument, and [`crate::reduce::normalise`] does **not** return persistent
/// ids: it allocates into the bump-allocated scratch tier, which is
/// deliberately not hash-consed (`syntax_internal::Terms::intern`), so two
/// structurally identical normal forms come back as two *different*
/// `TermId`s.  Without the promotion below, `leqLevel (Max 0 [a]) (Max 0 [a])`
/// with `a` a level *variable* normalises to two distinct ids for the same
/// `Var 2`, `subsumes` answers `false` for every pair, and the comparison
/// falls through to `not_leq` — which rejected every universe-polymorphic data
/// type (`data D {a} (A : Set a) : Set a`), because `fitsIn` compares the
/// constructor's sort against the data type's with `leqSort`.
///
/// Upstream has no tiers: `PlusLevel`'s atom is a `Term` and `subsumes`
/// compares it with the structural `Eq Term`.  Promoting is how this port
/// recovers exactly that equality — it is not a special case for any
/// syntactic shape, it restores the invariant the rest of this module (the
/// sort-and-merge in [`level_max_view`], the merge walk in [`level_max_diff`])
/// is already written against.
///
/// The cost is an intern-table lookup per node of each level atom, and the
/// retention is bounded by the number of *distinct* level atoms in the
/// development — level atoms are neutral terms of type `Level` (`Var`,
/// `MetaV`, a stuck `Def`), so this is not the "reduction garbage in the
/// intern table" that `Terms::intern`'s doc-comment warns about.
/// [`crate::reduce::whnf_promoting`] and `whnf_with`'s cache path already
/// promote reduction survivors for the same reason.
///
/// # Why each normalised atom is re-viewed
///
/// Upstream's `normalise` at `Level` turns an atom `Def primLevelMax [a, b]`
/// into a `Level` node, because `primLevelMax` is a `PrimFun` with a reduction
/// rule (`Primitive.hs`'s `mkPrimLevelMax`) — and `levelMax`'s flattening step
/// then absorbs it, which is what makes `a ⊔ b` and `b ⊔ a` *the same level*.
///
/// This port has no native evaluator for `PrimLevelZero`/`Suc`/`Max`: a
/// `Defn::Primitive` reduces only through its compiled clauses, and these three
/// have none.  So the atom survives `normalise` as an opaque `Def`, one summand
/// with no internal structure — and then `Set (a ⊔ b)` and `Set (b ⊔ a)` are
/// two *different* one-atom levels, and `Set (a ⊔ a)` does not even match
/// `Set a`.  Running [`level_view`]'s decoding over the normal form recovers
/// exactly the level `mkPrimLevelMax` would have produced, using the same
/// `levelSuc`/`levelLub` this module already has.
///
/// This is a route difference, not a semantic one: nothing is *skipped*, the
/// summands are decoded rather than guessed, and a decoded level is still
/// compared summand by summand below.
///
/// # The decoded summands are normalised in turn
///
/// An atom whose normal form is itself a `Level` node — a solved level meta
/// `_l Γ := 0 ⊔ _a Γ ⊔ _b Γ` — decodes to new summands, and those are
/// atoms of the *solution*, not yet normalised: upstream's `normalise` at
/// `Level` reaches them because it is structural (`instance Normalise
/// Level` normalises every `PlusLevel`).  They used to be kept as they came,
/// so once `_a` and `_b` were solved to `0`, `0 = 0 ⊔ _a Γ ⊔ _b Γ` looked
/// like "closed against neutral" and failed (`Succeed/Issue4725`,
/// `Issue8263`).  A worklist re-normalises whatever a decoding produces; it
/// ends because each round follows one solved meta or unfolds one level
/// primitive, and the occurs check rules out a meta inside its own solution.
fn normalise_level(tc: &mut Tc<'_>, a: &LevelView) -> TCM<LevelView> {
    let kit = crate::monad::builtin::builtin_level_kit(tc.st);
    let mut ps: Vec<PlusLevel> = Vec::with_capacity(a.plus.len());
    let mut constant = a.constant;
    let mut work: Vec<PlusLevel> = a.plus.iter().rev().copied().collect();
    let mut budget: u32 = 100_000;
    while let Some(p) = work.pop() {
        budget = budget.saturating_sub(1);
        if budget == 0 {
            return Err(crate::monad::base::TCErr::NotImplemented(
                "a level whose normal form did not settle (normalise_level)",
            ));
        }
        // `equalLevel`'s `normalise (a, b)` (`Conversion.hs:1686`) is a term
        // normalisation (a `Level` is no `Type`): a term site for the
        // confluence checker's `onlyReduceTypes` probe.
        let atom = if tc.env.flags.confluence_probe() {
            tc.scoped(|e| e.flags.set_term_site(true), |tc| crate::reduce::normalise(tc, p.atom))?
        } else {
            crate::reduce::normalise(tc, p.atom)?
        };
        let atom = tc.st.terms.promote(atom).get();
        let v = level_plus(&level_view_go(tc, kit, atom)?, p.n);
        constant = std::cmp::max(constant, v.constant);
        for q in v.plus.iter().rev() {
            // The promotion is the invariant this function exists to restore;
            // `level_view_go` reduces, and a reduct is a scratch id.
            let qa = tc.st.terms.promote(q.atom).get();
            if qa == atom {
                // The atom decoded to itself: it is in normal form.
                ps.push(PlusLevel { n: q.n, atom: qa });
            } else {
                work.push(PlusLevel { n: q.n, atom: qa });
            }
        }
    }
    Ok(level_max_view(
        &mut tc.st.terms,
        Tier::Scratch,
        constant,
        &ps,
    ))
}

/// Which metas a level is blocked on, as a blocker.
fn level_blocker(tc: &mut Tc<'_>, a: &LevelView, b: &LevelView) -> TCM<Blocker> {
    // `unblockOnAnyMetaIn <$> instantiateFull (a', b')` (`Conversion.hs:1718`;
    // `leqLevel`'s at :1557): *every* meta in the two levels, not only a
    // summand's head.  Collecting heads only made `F (?u ⊔ ?v) ≤ …` block on
    // nothing, i.e. `neverUnblock`, so a comparison that later metas would
    // have settled stayed stuck (TypeTopology `Quotient.Large-Variation`,
    // `UF.ImageAndSurjection-Variation.image` under a universe function `F`).
    let mut bs: Vec<Blocker> = Vec::new();
    for v in [a, b] {
        for p in &v.plus {
            let t = crate::meta_vars::instantiate_full::instantiate_full(tc, p.atom)?;
            let mut ms = Vec::new();
            crate::meta_vars::all_metas_in(tc, t, &mut ms);
            bs.extend(ms.into_iter().map(Blocker::UnblockOnMeta));
        }
    }
    // `unblockOnAny []` is `neverUnblock`, which is exactly right: a level with
    // no metas in it will never become comparable.
    Ok(Blocker::any(bs))
}

/// Is some summand's atom headed by a metavariable?  The stand-in for "not
/// `isNeutral`" in `equalLevel`'s closed-vs-neutral arms and `leqLevel`'s
/// `neutralOrClosed`.
fn has_meta(tc: &mut Tc<'_>, v: &LevelView) -> TCM<bool> {
    for p in &v.plus {
        let t = crate::reduce::instantiate(tc, p.atom)?;
        if matches!(tc.st.terms.view(t), Term::MetaV(..)) {
            return Ok(true);
        }
    }
    Ok(false)
}

/// `any hasMeta` over a level's summands (`Conversion.hs:1829-1831`):
///
/// ```haskell
/// hasMeta (SinglePlus (Plus _ Blocked{})) = True
/// hasMeta (SinglePlus (Plus _ a))         = isJust $ firstMeta $ ignoreBlocking a
/// hasMeta (SingleClosed _)                = False
/// ```
///
/// A meta *anywhere* in an atom, not only at its head.  Checking the head
/// only sent `lsuc (⨆ n X) == lsuc (⨆ _50 _52)` to the pointwise
/// `equalAtom` arm, where upstream postpones (its last arm: there are
/// metas), and the comparison failed before the metas were solved by the
/// rest of the term: a wrong reject in stdlib's
/// `Data.Product.Nary.NonDependent` (`Removeₙ`).  A blocked atom is blocked
/// on a meta, which the deep walk finds too.  `noMetas` (the last arms of
/// `equalLevel` and `leqLevel`) is the same walk.
///
/// The `isNeutral` / `neutralOrClosed` tests (an atom that is `NotBlocked`)
/// are a different question, and [`has_meta`] still answers those.
fn has_meta_deep(tc: &mut Tc<'_>, v: &LevelView) -> TCM<bool> {
    for p in &v.plus {
        let t = crate::meta_vars::instantiate_full::instantiate_full(tc, p.atom)?;
        let mut ms = Vec::new();
        crate::meta_vars::all_metas_in(tc, t, &mut ms);
        if !ms.is_empty() {
            return Ok(true);
        }
    }
    Ok(false)
}

/// Upstream's `a == b` on two level atoms: `Eq Term`, which ignores what
/// [`crate::syntax_internal::ord::compare_term`] ignores (`ConInfo`, a
/// projection's origin, ...).  Id equality is the fast path.
fn same_atom(terms: &crate::syntax_internal::Terms, a: TermId, b: TermId) -> bool {
    a == b
        || crate::syntax_internal::ord::compare_term(terms, a, b) == std::cmp::Ordering::Equal
}

/// `subsumes` from `leqLevel` (`Conversion.hs:1616`).
fn subsumes(terms: &crate::syntax_internal::Terms, x: Single, y: Single) -> bool {
    match (x, y) {
        (Single::Closed(m), Single::Closed(n)) => m >= n,
        (Single::Plus(p), Single::Closed(n)) => p.n >= n,
        (Single::Plus(p), Single::Plus(q)) => p.n >= q.n && same_atom(terms, p.atom, q.atom),
        // A closed level never subsumes a summand: the atom could be anything.
        (Single::Closed(_), Single::Plus(_)) => false,
    }
}

/// `strictlySubsumes` from `equalLevel`'s `removeSubsumed`.
fn strictly_subsumes(terms: &crate::syntax_internal::Terms, x: Single, y: Single) -> bool {
    match (x, y) {
        (Single::Closed(m), Single::Closed(n)) => m > n,
        (Single::Plus(p), Single::Closed(n)) => p.n > n,
        (Single::Plus(p), Single::Plus(q)) => p.n > q.n && same_atom(terms, p.atom, q.atom),
        (Single::Closed(_), Single::Plus(_)) => false,
    }
}

/// `leqLevel`.
pub fn leq_level(tc: &mut Tc<'_>, a0: &LevelView, b0: &LevelView) -> TCM<()> {
    crate::constraints::catch_level_constraint(tc, Comparison::CmpLeq, a0, b0, |tc| {
        crate::stats::bump(crate::stats::Counter::CompareLevels);
        let a = normalise_level(tc, a0)?;
        let b = normalise_level(tc, b0)?;
        if a == b {
            return Ok(());
        }
        // `wrap`, `Conversion.hs:1559`:
        //
        // ```haskell
        // wrap m = m `catchError` \case
        //   TypeError{} -> notok
        //   err         -> throwError err
        // ```
        //
        // applied to the whole case analysis.  So `leqLevel` reports its
        // *own* verdict — `NotLeqSort` on the two levels it was called with —
        // whatever a nested `equalLevel` or `leqLevel` had to say.  Since the
        // recursion here is `leq_level_go` calling itself where upstream
        // calls `leqLevel`, one wrap at this level is the outermost one and
        // wins exactly as upstream's does.  `PatternErr` is not a `TypeError`
        // and passes through, which is what keeps postponement working.
        match leq_level_go(tc, &a, &b) {
            Err(TCErr::TypeError(_)) => not_leq(tc, &a, &b),
            r => r,
        }
    })
}

fn leq_level_go(tc: &mut Tc<'_>, a: &LevelView, b: &LevelView) -> TCM<()> {
    crate::conversion::deeper(tc, "leqLevel", |tc| {
        let as_ = a.max_view();
        let bs = b.max_view();

        // 0 ≤ any
        if a.as_closed() == Some(0) {
            return Ok(());
        }
        // any ≤ 0
        if b.as_closed() == Some(0) {
            for s in &as_ {
                equal_level(tc, &s.un_single(), &LevelView::closed(0))?;
            }
            return Ok(());
        }
        // closed ≤ closed
        if let (Some(m), Some(n)) = (a.as_closed(), b.as_closed()) {
            return if m <= n { Ok(()) } else { not_leq(tc, a, b) };
        }
        // closed ≤ b
        if let Some(m) = a.as_closed() {
            if m <= b.lower_bound() {
                return Ok(());
            }
        }
        // as ≤ neutral/closed, but `a`'s lower bound is already too big
        if !has_meta(tc, b)? && a.lower_bound() > b.lower_bound() {
            return not_leq(tc, a, b);
        }
        // ⊔ as ≤ single
        if as_.len() > 1 && bs.len() == 1 {
            for s in &as_ {
                leq_level_go(tc, &s.un_single(), b)?;
            }
            return Ok(());
        }
        // reduce constants: subtract the common offset from both sides.
        let min_n = std::cmp::min(plus_offset(a), plus_offset(b));
        if min_n > 0 {
            let a2 = sub_level(min_n, a).expect("levelPlusView's offset is subtractable");
            let b2 = sub_level(min_n, b).expect("levelPlusView's offset is subtractable");
            return leq_level_go(tc, &a2, &b2);
        }
        // remove subsumed summands of `a`
        let kept: Vec<Single> = as_
            .iter()
            .copied()
            .filter(|x| !bs.iter().any(|y| subsumes(&tc.st.terms, *y, *x)))
            .collect();
        if kept.len() < as_.len() {
            let a2 = un_singles(&mut tc.st.terms, Tier::Scratch, &kept);
            return leq_level_go(tc, &a2, b);
        }
        // Anything else: a type error if there is nothing left to learn,
        // otherwise wait for a meta.
        if !has_meta_deep(tc, a)? && !has_meta_deep(tc, b)? {
            not_leq(tc, a, b)
        } else {
            let blocker = level_blocker(tc, a, b)?;
            pattern_violation(blocker)
        }
    })
}

/// The offset `levelPlusView` would factor out.
fn plus_offset(a: &LevelView) -> u32 {
    let from_plus = a.plus.iter().map(|p| p.n).min();
    match (a.constant, from_plus) {
        (0, Some(m)) if !a.plus.is_empty() => m,
        (c, Some(m)) => std::cmp::min(c, m),
        (c, None) => c,
    }
}

/// `leqLevel`'s `notok` (`Conversion.hs:1556`):
///
/// ```haskell
/// notok = unlessM typeInType $ typeError $ NotLeqSort (Type a) (Type b)
/// ```
///
/// The two levels are wrapped in `Type`, i.e. `Sort::Univ(UType, _)`, because
/// the constructor takes sorts.
///
/// # `unlessM typeInType`
///
/// This is where `--type-in-type` actually bites, and it is the *only* one of
/// `leqSort`'s failure paths that it touches: `leqSort`'s own `notok`
/// (`Conversion.hs:1442`, inside `postponeIfBlocked`) raises `NotLeqSort`
/// unconditionally, and it is `leqLevel` — reached from the
/// `Univ l1 =< Univ l2` case — that upstream makes silent. So
/// `data D : Set where c : (f : (A : Set) → A → A) → D` passes `fitsIn` under
/// the flag because `fitSort`'s `leqSort Set₁ Set₀` bottoms out in
/// `leqLevel 1 0` and this returns `()`.
fn not_leq(tc: &mut Tc<'_>, a: &LevelView, b: &LevelView) -> TCM<()> {
    if tc.st.pragma_options().type_in_type() {
        return Ok(());
    }
    let la = alloc(&mut tc.st.terms, Tier::Scratch, a);
    let lb = alloc(&mut tc.st.terms, Tier::Scratch, b);
    let s1 = tc.st.terms.univ_sort(Tier::Scratch, Univ::UType, la);
    let s2 = tc.st.terms.univ_sort(Tier::Scratch, Univ::UType, lb);
    crate::conversion::not_leq_sort(tc, s1, s2)
}

/// `equalLevel`.
pub fn equal_level(tc: &mut Tc<'_>, a0: &LevelView, b0: &LevelView) -> TCM<()> {
    crate::stats::bump(crate::stats::Counter::CompareLevels);
    let a1 = normalise_level(tc, a0)?;
    let b1 = normalise_level(tc, b0)?;
    // `removeSubsumed`: drop summands that the *other* side strictly subsumes.
    let (av, bv) = (a1.max_view(), b1.max_view());
    let a_kept: Vec<Single> = av
        .iter()
        .copied()
        .filter(|x| !bv.iter().any(|y| strictly_subsumes(&tc.st.terms, *y, *x)))
        .collect();
    let b_kept: Vec<Single> = bv
        .iter()
        .copied()
        .filter(|x| !av.iter().any(|y| strictly_subsumes(&tc.st.terms, *y, *x)))
        .collect();
    let a = un_singles(&mut tc.st.terms, Tier::Scratch, &a_kept);
    let b = un_singles(&mut tc.st.terms, Tier::Scratch, &b_kept);
    if a == b {
        return Ok(());
    }
    crate::constraints::catch_level_constraint(tc, Comparison::CmpEq, &a, &b, |tc| {
        equal_level_go(tc, &a, &b)
    })
}

fn equal_level_go(tc: &mut Tc<'_>, a: &LevelView, b: &LevelView) -> TCM<()> {
    crate::conversion::deeper(tc, "equalLevel", |tc| {
        let as_ = a.max_view();
        let bs = b.max_view();

        // closed == closed
        if let (Some(m), Some(n)) = (a.as_closed(), b.as_closed()) {
            return if m == n { Ok(()) } else { not_equal_level(tc, a, b) };
        }
        // closed == neutral
        if a.as_closed().is_some() && !has_meta(tc, b)? && !b.plus.is_empty() {
            return not_equal_level(tc, a, b);
        }
        if b.as_closed().is_some() && !has_meta(tc, a)? && !a.plus.is_empty() {
            return not_equal_level(tc, a, b);
        }
        // closed == b, with the closed side below `b`'s lower bound
        if let Some(m) = a.as_closed() {
            if m < b.lower_bound() {
                return not_equal_level(tc, a, b);
            }
        }
        if let Some(n) = b.as_closed() {
            if n < a.lower_bound() {
                return not_equal_level(tc, a, b);
            }
        }
        // 0 == a ⊔ b
        if a.as_closed() == Some(0) && bs.len() > 1 {
            for s in &bs {
                equal_level(tc, &LevelView::closed(0), &s.un_single())?;
            }
            return Ok(());
        }
        if b.as_closed() == Some(0) && as_.len() > 1 {
            for s in &as_ {
                equal_level(tc, &s.un_single(), &LevelView::closed(0))?;
            }
            return Ok(());
        }
        // meta == meta, at the same offset
        if let (&[Single::Plus(p)], &[Single::Plus(q)]) = (&as_[..], &bs[..]) {
            let pa = crate::reduce::instantiate(tc, p.atom)?;
            let qa = crate::reduce::instantiate(tc, q.atom)?;
            if p.n == q.n {
                if let (Term::MetaV(x, _), Term::MetaV(y, _)) =
                    (tc.st.terms.view(pa), tc.st.terms.view(qa))
                {
                    let xs: Vec<_> = tc.st.terms.spine(pa).to_vec();
                    let ys: Vec<_> = tc.st.terms.spine(qa).to_vec();
                    let lvl = level_type(tc);
                    return crate::conversion::atom::compare_metas(
                        tc,
                        Comparison::CmpEq,
                        CompareAs::AsTermsOf(lvl),
                        x,
                        &xs,
                        y,
                        &ys,
                    );
                }
            }
        }
        // meta == any: solve `?x as := b - k`.
        if let &[Single::Plus(p)] = &as_[..] {
            let pa = crate::reduce::instantiate(tc, p.atom)?;
            if let Term::MetaV(x, _) = tc.st.terms.view(pa) {
                if let Some(b2) = sub_level(p.n, b) {
                    let es: Vec<_> = tc.st.terms.spine(pa).to_vec();
                    return assign_level_meta(tc, x, &es, &b2);
                }
            }
        }
        if let &[Single::Plus(q)] = &bs[..] {
            let qa = crate::reduce::instantiate(tc, q.atom)?;
            if let Term::MetaV(y, _) = tc.st.terms.view(qa) {
                if let Some(a2) = sub_level(q.n, a) {
                    let es: Vec<_> = tc.st.terms.spine(qa).to_vec();
                    return assign_level_meta(tc, y, &es, &a2);
                }
            }
        }
        // a' ⊔ b == b   and   a == b' ⊔ a
        if let Some(a2) = level_max_diff(&tc.st.terms, a, b) {
            if b.as_closed() != Some(0) {
                return leq_level(tc, &a2, b);
            }
        }
        if let Some(b2) = level_max_diff(&tc.st.terms, b, a) {
            if a.as_closed() != Some(0) {
                return leq_level(tc, &b2, a);
            }
        }
        // neutral/closed == neutral/closed, pointwise
        if as_.len() == bs.len() && !has_meta_deep(tc, a)? && !has_meta_deep(tc, b)? {
            // Upstream's `(===)` is `a === b = unlessM typeInType $ do lvl <-
            // levelType'; equalAtom (AsTermsOf lvl) a b` (`Conversion.hs:1811`),
            // so under `--type-in-type` the whole pointwise comparison is
            // skipped rather than run and forgiven.  The difference is not
            // cosmetic: `equalAtom` can *solve metas*, and upstream declines to
            // here, so running it and discarding the verdict would close a meta
            // Agda leaves open.
            if tc.st.pragma_options().type_in_type() {
                return Ok(());
            }
            let lvl = level_type(tc);
            // The pairing is positional, as upstream's `zipWithM_`: it is
            // right because both sides were sorted by upstream's `Ord Term`
            // (`syntax_internal::ord`), under which equal atoms sort alike
            // whatever their handles.
            for (x, y) in as_.iter().zip(bs.iter()) {
                // `(===) on levelTm`: `equalAtom` starts with `unLevel`, i.e.
                // `reallyUnLevelView`, which turns `Plus n a` into `lsuc^n a`
                // and so compares two summands by offset and then atom.
                // [`un_level`] only unwraps offset 0, and two `Term::Level`
                // nodes reaching `compare_atom_heads` (which has no arm for
                // them) failed even when equal: `@3 + 1 /= @3 + 1` in
                // TypeTopology `Quotient.Large-Variation`.
                if let (Single::Plus(p), Single::Plus(q)) = (x, y) {
                    if p.n != q.n {
                        return not_equal_level(tc, a, b);
                    }
                    crate::conversion::atom::compare_atom(
                        tc,
                        Comparison::CmpEq,
                        CompareAs::AsTermsOf(lvl),
                        p.atom,
                        q.atom,
                    )?;
                    continue;
                }
                // Two closed summands.  Upstream's `equalAtom` sees them
                // through `unLevel` = `reallyUnLevelView` (`Level.hs:117-135`,
                // `unConstV`) as `lsuc^m lzero` and `lsuc^n lzero`, and
                // compares those `lsuc` spines argument by argument at type
                // `Level`, ending in `equalLevel`'s closed == closed arm
                // (`Conversion.hs:1756-1758`): equal exactly when `m == n`.
                // Two `Term::Level` nodes holding the same constant are not
                // one handle, and `compare_atom` has no arm for them, so
                // `2 ⊔ a ⊔ b == 2 ⊔ a' ⊔ b'` failed on `2 /= 2` whatever the
                // atoms were (grammars `Combinator.Grammars.Dyck`).
                if let (Single::Closed(m), Single::Closed(n)) = (x, y) {
                    if m != n {
                        return not_equal_level(tc, a, b);
                    }
                    continue;
                }
                let xv = x.un_single();
                let yv = y.un_single();
                let xt = level_tm(&mut tc.st.terms, Tier::Scratch, &xv);
                let yt = level_tm(&mut tc.st.terms, Tier::Scratch, &yv);
                crate::conversion::atom::compare_atom(
                    tc,
                    Comparison::CmpEq,
                    CompareAs::AsTermsOf(lvl),
                    xt,
                    yt,
                )?;
            }
            return Ok(());
        }
        if !has_meta_deep(tc, a)? && !has_meta_deep(tc, b)? {
            not_equal_level(tc, a, b)
        } else {
            let blocker = level_blocker(tc, a, b)?;
            pattern_violation(blocker)
        }
    })
}

/// `assignE DirEq x as (levelTm b) (AsTermsOf lvl) (===)`.
fn assign_level_meta(
    tc: &mut Tc<'_>,
    x: agda_syntax::common::MetaId,
    es: &[crate::syntax_internal::Elim],
    b: &LevelView,
) -> TCM<()> {
    let v = level_tm(&mut tc.st.terms, Tier::Scratch, b);
    let lvl = level_type(tc);
    crate::conversion::assign_e(
        tc,
        CompareDirection::DirEq,
        x,
        es,
        v,
        CompareAs::AsTermsOf(lvl),
        |tc, u, w| {
            crate::conversion::atom::compare_atom(
                tc,
                Comparison::CmpEq,
                CompareAs::AsTermsOf(lvl),
                u,
                w,
            )
        },
    )
}

/// The type `Level`.
///
/// ```haskell
/// levelType' :: (HasBuiltins m) => m (Maybe Type)
/// levelType' = fmap (El LevelUniv) <$> getBuiltin' builtinLevel
/// ```
///
/// This asks the builtin table, through [`crate::monad::builtin::level_type_`],
/// and gets the real `Agda.Primitive.Level` — `El LevelUniv (Def Level [])` —
/// whenever `{-# BUILTIN LEVEL #-}` has been bound.
///
/// # The fall-back, and why it is not the same thing
///
/// Upstream's `levelType'` is a `Maybe`, and every caller in `Conversion.hs`
/// reaches it through `levelType`, which *aborts* when the builtin is unbound.
/// This port cannot abort: `conversion` is exercised by unit tests and by the
/// front end before any `BUILTIN` pragma has run, and a hard error there would
/// turn "no `Agda.Primitive` on the include path" into a conversion failure.
/// So the unbound case keeps the historical `Set₀` stand-in.
///
/// `Set₀` is a sound *label* — `compareAtom` at `AsTermsOf lvl` does not reduce
/// the type, it only reads it to decide whether to eta-expand, and neither
/// `Set₀` nor `Level` is an eta record — but it is not sound everywhere the
/// type escapes `conversion`.  `rules::term::check_level` checks a level
/// *expression* against it (`checkLevel`), and checking `ℓ` against `Set₀`
/// rather than against `Level` is a real mismatch, not a cosmetic one.  That is
/// the deferred half this now closes for every module that binds the builtin,
/// which since `Rules/Builtin.hs` landed is every module that imports
/// `Agda.Primitive`.
pub fn level_type_pub(tc: &mut Tc<'_>) -> crate::syntax_internal::Type {
    level_type(tc)
}

fn level_type(tc: &mut Tc<'_>) -> crate::syntax_internal::Type {
    if let Some(t) = crate::monad::builtin::level_type_(tc) {
        return t;
    }
    set0(tc)
}

/// The `Set₀` stand-in, used only when `BUILTIN LEVEL` is unbound.
fn set0(tc: &mut Tc<'_>) -> crate::syntax_internal::Type {
    let l0 = tc.st.terms.closed_level(Tier::Persistent, 0);
    let s = tc
        .st
        .terms
        .univ_sort(Tier::Persistent, crate::syntax_internal::Univ::UType, l0);
    let term = tc.st.terms.sort_term(Tier::Persistent, s);
    crate::syntax_internal::Type { sort: s, term }
}

/// `equalLevel`'s `notOk` (`Conversion.hs:1715`):
///
/// ```haskell
/// notok = unlessM typeInType notOk
/// notOk = failConversion CmpEq (Level a') (Level b') (AsTermsOf lvl)
/// ```
///
/// `AsTermsOf` makes the tag `UnequalTerms`, by
/// `conversion::fail_conversion`'s rule.  `a'`/`b'` are the levels
/// *after* `removeSubsumed`, which is what `equal_level` passes down.
///
/// The `Level` wrapper is upstream's and is built here directly rather than
/// through `level_tm`, which collapses `Max 0 [Plus 0 t]` to `t`: the
/// collapsing is `levelTm`'s job when a level is used as a *term*, and this
/// one is only ever printed.
fn not_equal_level(tc: &mut Tc<'_>, a: &LevelView, b: &LevelView) -> TCM<()> {
    // `unlessM typeInType`, as at `not_leq`.
    if tc.st.pragma_options().type_in_type() {
        return Ok(());
    }
    let la = alloc(&mut tc.st.terms, Tier::Scratch, a);
    let lb = alloc(&mut tc.st.terms, Tier::Scratch, b);
    let ta = tc.st.terms.level_term(Tier::Scratch, la);
    let tb = tc.st.terms.level_term(Tier::Scratch, lb);
    let lvl = level_type(tc);
    crate::conversion::fail_conversion(
        tc,
        Comparison::CmpEq,
        ta,
        tb,
        CompareAs::AsTermsOf(lvl),
    )
}

/// `Sort`-shaped helper used by `sorts.rs`: is this `Sort` a `Univ` whose level
/// we can read out?
#[must_use]
pub fn univ_level(s: Sort) -> Option<(crate::syntax_internal::Univ, LevelId)> {
    match s {
        Sort::Univ(u, l) => Some((u, l)),
        _ => None,
    }
}

/// Used by [`crate::constraints`] when it re-runs a stored `LevelCmp`.
pub fn compare_level_terms(
    tc: &mut Tc<'_>,
    cmp: Comparison,
    a: TermId,
    b: TermId,
) -> TCM<()> {
    let av = match tc.st.terms.view(a) {
        Term::Level(l) => view(&tc.st.terms, l),
        _ => atomic(a),
    };
    let bv = match tc.st.terms.view(b) {
        Term::Level(l) => view(&tc.st.terms, l),
        _ => atomic(b),
    };
    compare_level(tc, cmp, &av, &bv)
}

