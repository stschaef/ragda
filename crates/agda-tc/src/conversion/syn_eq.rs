//! `Agda.TypeChecking.SyntacticEquality`: "a syntactic equality check that
//! takes meta instantiations into account, but does not reduce".
//!
//! `compareAs` opens with it (`Conversion.hs:165`):
//!
//! ```haskell
//! guardPointerEquality u v "pointer equality: terms" $ SynEq.checkSyntacticEquality u v
//!   (\_ _ -> … return ()) $ \u v -> do …
//! ```
//!
//! # Why it is not optional
//!
//! [`super::syntactically_equal`] is handle equality, exact only in the
//! hash-consed persistent tier.  Two scratch terms that are the same term —
//! typically the same type rebuilt twice by substitution, or one side still
//! mentioning a meta the other has instantiated — compared unequal, and the
//! conversion checker then walked both *by reduction*.  On
//! `Succeed/Issue8263`, once `useInjectivity` solved the metas that had kept
//! the last declaration postponed, every `coerce` compared two copies of the
//! same `is-equiv (…)` type that way, at 2-5 million scratch nodes each: 18 GB
//! of peak RSS and 40 s.  Upstream's walk finds them equal in one traversal.
//!
//! # Deviations from the Haskell original
//!
//! * Iterative over an explicit stack of pairs, with a visited set on the
//!   *pair* of handles, so a shared sub-dag is walked once (upstream's
//!   `unsafeComparePointers` is the pointer half of that).
//! * Returns only the verdict, not the two terms "instantiated as far as they
//!   are equal": the comparison that follows a `false` instantiates as it goes.
//! * `Abs` against `NoAbs` in a `PiSort` is reported unequal (in a `Lam` or
//!   a `Pi` the `NoAbs` body is raised, as upstream: [`abs_bodies`]).
//! * Two levels whose summands do not pair up head for head are compared
//!   as canonical `levelMax` views instead of positionally; see
//!   [`step_level`].  This one answers "equal" where upstream might answer
//!   "unequal", but only for two levels with the same canonical form.
//!
//! Every other deviation answers "unequal" where upstream might answer
//! "equal", so the worst case is the full comparison it replaces.  "Equal" is
//! only answered for a structural match after instantiation (levels up to
//! their canonical form), which is definitional equality.

use crate::monad::base::{Tc, TCM};
use crate::syntax_internal::{
    Abs, AbsKind, DomId, Elim, LevelId, PlusLevel, Sort, SortId, Term, TermId, Tier,
};
use rustc_hash::FxHashSet;
use super::levels;

/// `checkSyntacticEquality u v s f` (`SyntacticEquality.hs:72-89`), with the
/// fuel of `--syntactic-equality=N` / `--no-syntactic-equality`:
///
/// ```haskell
/// checkSyntacticEquality u v s f =
///   ifM syntacticEqualityFuelRemains
///   {-then-} (checkSyntacticEquality' u v s (\u v -> localTC decreaseFuel (f u v)))
///   {-else-} (uncurry f =<< instantiate (u, v))
/// ```
///
/// `equal` is the test and the success continuation `s` in one (`Some` is
/// `s`'s result); `unequal` is `f`, which instantiates the heads itself.
/// With fuel left and the test failing, `unequal` runs with one unit less;
/// with none left the test is not run at all.
///
/// The fuel is kept as units *spent* in the environment
/// ([`crate::monad::base::ColdEnv::syntactic_equality_spent`]) against the
/// module's option, which is upstream's `eSyntacticEqualityFuel` set from
/// `optSyntacticEquality` when the module's check starts
/// (`Interaction/Imports.hs:1402-1403`).
///
/// # Handle equality
///
/// [`super::syntactically_equal`] (handle equality in the hash-consed tier)
/// stands for upstream's `guardPointerEquality`, which is outside this check
/// and so independent of the fuel.  The two callers upstream guards
/// (`compareAs`, `equalSort`) test it before calling this; the two it does
/// not (`leqSort`, `antiUnify`) have it inside `equal`, as the fast path of
/// the syntactic check, where it stops with the fuel.
pub fn check_syntactic_equality<R>(
    tc: &mut Tc<'_>,
    equal: impl FnOnce(&mut Tc<'_>) -> TCM<Option<R>>,
    unequal: impl FnOnce(&mut Tc<'_>) -> TCM<R>,
) -> TCM<R> {
    let Some(fuel) = tc.st.pragma_options().syntactic_equality else {
        // `Strict.Nothing`: unlimited, and `decreaseFuel` is the identity.
        return match equal(tc)? {
            Some(r) => Ok(r),
            None => unequal(tc),
        };
    };
    if fuel <= tc.env.cold.syntactic_equality_spent {
        return unequal(tc);
    }
    if let Some(r) = equal(tc)? {
        return Ok(r);
    }
    tc.scoped(
        |e| std::rc::Rc::make_mut(&mut e.cold).syntactic_equality_spent += 1,
        unequal,
    )
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Pair {
    T(TermId, TermId),
    S(SortId, SortId),
    L(LevelId, LevelId),
    D(DomId, DomId),
}

/// `checkSyntacticEquality u v`: are `u` and `v` the same term once their
/// solved metas are instantiated?
///
/// # The scratch it builds is reclaimed on the way out
///
/// The walk is a pure query: the only thing it allocates is the
/// instantiations of the metas it passes ([`crate::reduce::instantiate`] and
/// [`crate::reduce::instantiate_sort`] build the substituted solution in the
/// scratch tier), it writes nothing to the state, and it returns only a
/// verdict, so no handle above the entry watermark can survive the call.
/// Upstream's instantiations are lazy thunks the GC collects; here every one
/// is a full copy of the solution's body, and on `Succeed/Issue8263` this
/// function alone built 12.4 million scratch nodes (a third of the file's
/// total) that the arena, which has no other reset point in a declaration,
/// kept until exit.
pub fn syntactic_equal(tc: &mut Tc<'_>, u: TermId, v: TermId) -> TCM<bool> {
    // "Writes nothing to the state" is checked, not assumed:
    // `TCState::truncate_query_scratch` promotes first if it did.
    let (mark, stamp) = tc.st.query_mark();
    let r = syntactic_equal_go(tc, u, v);
    tc.st.truncate_query_scratch(&mark, stamp);
    r
}

/// `checkSyntacticEquality` at `Sort` (`leqSort`, `Conversion.hs:1432`;
/// `equalSort`, `:1866`).  Scratch reclaimed as in [`syntactic_equal`].
/// Two sorts upstream holds as one `FunSort` are one here too: the arena's
/// `pi_sort` is `piSort`'s smart constructor (`Succeed/Issue4570`).
pub fn syntactic_equal_sort(tc: &mut Tc<'_>, a: SortId, b: SortId) -> TCM<bool> {
    let (mark, stamp) = tc.st.query_mark();
    let r = syntactic_equal_pair(tc, Pair::S(a, b));
    tc.st.truncate_query_scratch(&mark, stamp);
    r
}

fn syntactic_equal_go(tc: &mut Tc<'_>, u: TermId, v: TermId) -> TCM<bool> {
    syntactic_equal_pair(tc, Pair::T(u, v))
}

fn syntactic_equal_pair(tc: &mut Tc<'_>, start: Pair) -> TCM<bool> {
    let mut stack: Vec<Pair> = vec![start];
    let mut seen: FxHashSet<Pair> = FxHashSet::default();
    while let Some(p) = stack.pop() {
        if !seen.insert(p) {
            continue;
        }
        let ok = match p {
            Pair::T(a, b) => step_term(tc, &mut stack, a, b)?,
            Pair::S(a, b) => step_sort(tc, &mut stack, a, b)?,
            Pair::L(a, b) => step_level(tc, &mut stack, a, b)?,
            Pair::D(a, b) => step_dom(tc, &mut stack, a, b),
        };
        if !ok {
            if syn_eq_debug() {
                debug_difference(tc, start, p);
            }
            return Ok(false);
        }
    }
    Ok(true)
}

/// `RAGDA_SYNEQ_DEBUG`: for every syntactic-equality test that answers
/// "unequal", the heads of the pair it started from and of the first pair
/// that differed, on stderr.  Triage only (which subterm of two terms that
/// should be one keeps the conversion checker from stopping early).
fn syn_eq_debug() -> bool {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ON.get_or_init(|| std::env::var_os("RAGDA_SYNEQ_DEBUG").is_some())
}

fn debug_difference(tc: &mut Tc<'_>, start: Pair, at: Pair) {
    fn head(tc: &mut Tc<'_>, t: TermId) -> String {
        let t = crate::reduce::instantiate(tc, t).unwrap_or(t);
        let n = tc.st.terms.spine(t).len();
        let es: String = tc
            .st
            .terms
            .spine(t)
            .iter()
            .map(|e| match e {
                Elim::Apply(..) => 'a',
                Elim::Proj(..) => 'p',
                Elim::IApply(..) => 'i',
            })
            .collect();
        match tc.st.terms.view(t) {
            Term::Var(i, _) => format!("Var {i} [{es}]"),
            Term::Def(f, _) => format!("Def {} [{es}]", tc.st.terms.qname(f)),
            Term::Con(c, _, _) => {
                let q = tc.st.terms.con_head(c).name;
                format!("Con {} [{es}]", tc.st.terms.qname(q))
            }
            Term::MetaV(x, _) => format!("Meta {} [{es}]", x.id),
            Term::Lam(_, b) => format!("Lam({:?})", b.kind),
            Term::Pi(_, b) => format!("Pi({:?})", b.kind),
            Term::Lit(_) => "Lit".into(),
            Term::Sort(_) => "Sort".into(),
            Term::Level(_) => "Level".into(),
            Term::DontCare(_) => "DontCare".into(),
            Term::Dummy(..) => format!("Dummy/{n}"),
        }
    }
    let show = |tc: &mut Tc<'_>, p: Pair| match p {
        Pair::T(a, b) => format!("{}  /  {}", head(tc, a), head(tc, b)),
        Pair::S(..) => "sorts".into(),
        Pair::L(..) => "levels".into(),
        Pair::D(..) => "doms".into(),
    };
    let (s, d) = (show(tc, start), show(tc, at));
    eprintln!("SYNEQ {s}  ##  {d}");
    // `RAGDA_SYNEQ_BT=<text>`: who asked, for a starting pair whose line
    // contains `<text>` (the `agda_tc` frames of the backtrace, innermost
    // first, consecutive repeats dropped).
    if let Ok(pat) = std::env::var("RAGDA_SYNEQ_BT") {
        if s.contains(&pat) {
            let bt = std::backtrace::Backtrace::force_capture().to_string();
            let mut last = String::new();
            let mut out = String::new();
            for l in bt.lines() {
                let l = l.trim();
                let Some(i) = l.find("agda_tc::") else { continue };
                let f = l[i..].to_string();
                if f != last {
                    out.push_str(&f);
                    out.push_str(" < ");
                    last = f;
                }
            }
            eprintln!("  BT: {out}");
        }
    }
    // `RAGDA_SYNEQ_DEBUG=2`: the differing pair in full (raw, cut at 600
    // characters a side).  Forces what it prints.
    if std::env::var("RAGDA_SYNEQ_DEBUG").is_ok_and(|v| v == "2") {
        if let Pair::T(a, b) = at {
            let raw = |tc: &mut Tc<'_>, t: TermId| {
                let t = crate::reduce::instantiate(tc, t).unwrap_or(t);
                tc.st.terms.force_deep(t);
                let s = agda_syntax::common::pretty::render(&crate::pretty::raw_term(&tc.st.terms, t));
                s.chars().take(600).collect::<String>()
            };
            let (x, y) = (raw(tc, a), raw(tc, b));
            eprintln!("  L: {x}\n  R: {y}");
        }
    }
}

fn same_info(
    tc: &Tc<'_>,
    a: crate::syntax_internal::ArgInfoId,
    b: crate::syntax_internal::ArgInfoId,
) -> bool {
    // `instance SynEq ArgInfo`: hiding, modality and annotation; "do not
    // ignore 'ArgInfo', or test/fail/UnequalHiding will pass".
    if a == b {
        return true;
    }
    let (x, y) = (tc.st.terms.arg_info(a), tc.st.terms.arg_info(b));
    x.hiding == y.hiding
        && agda_syntax::common::same_modality(&x.modality, &y.modality)
        && x.annotation == y.annotation
}

fn push_spines(tc: &Tc<'_>, stack: &mut Vec<Pair>, es1: &[Elim], es2: &[Elim]) -> bool {
    if es1.len() != es2.len() {
        return false;
    }
    for (e1, e2) in es1.iter().zip(es2) {
        match (*e1, *e2) {
            (Elim::Proj(_, f), Elim::Proj(_, g)) => {
                if f != g {
                    return false;
                }
            }
            (Elim::Apply(i1, a), Elim::Apply(i2, b)) => {
                if !same_info(tc, i1, i2) {
                    return false;
                }
                stack.push(Pair::T(a, b));
            }
            // `(IApply u v *** IApply u' v') <$!> synEq r r'`: only the
            // argument is compared.
            (Elim::IApply(_, _, r1), Elim::IApply(_, _, r2)) => stack.push(Pair::T(r1, r2)),
            _ => return false,
        }
    }
    true
}

fn step_term(tc: &mut Tc<'_>, stack: &mut Vec<Pair>, a: TermId, b: TermId) -> TCM<bool> {
    if super::syntactically_equal(a, b) {
        return Ok(true);
    }
    // Two pending substitutions of one body by equal substitutions are one
    // term; upstream's `unsafeComparePointers` on a shared thunk.
    if tc.st.terms.deferred_same(a, b) {
        return Ok(true);
    }
    let a = crate::reduce::instantiate(tc, a)?;
    let b = crate::reduce::instantiate(tc, b)?;
    if super::syntactically_equal(a, b) {
        return Ok(true);
    }
    // A `Level` node against a term that is not one (a solved level meta
    // against `lsuc ℓ` as written, say): both are levels, so the other is
    // read as the level `t + 0` and the two are compared as levels, up to
    // their canonical form (see [`step_level`]).
    let is_level = |tc: &Tc<'_>, t| matches!(tc.st.terms.term(t), Term::Level(_));
    if is_level(tc, a) != is_level(tc, b) {
        let as_level = |tc: &mut Tc<'_>, t: TermId| match tc.st.terms.view(t) {
            Term::Level(l) => l,
            _ => tc.st.terms.max_level(Tier::Scratch, 0, &[PlusLevel { n: 0, atom: t }]),
        };
        let (l, m) = (as_level(tc, a), as_level(tc, b));
        stack.push(Pair::L(l, m));
        return Ok(true);
    }
    let terms = &tc.st.terms;
    Ok(match (terms.term(a), terms.term(b)) {
        (Term::Var(i, _), Term::Var(j, _)) if i == j => {
            let (es1, es2) = (terms.spine(a).to_vec(), terms.spine(b).to_vec());
            push_spines(tc, stack, &es1, &es2)
        }
        (Term::Con(c, _, _), Term::Con(d, _, _))
            if terms.con_head(c).name == terms.con_head(d).name =>
        {
            let (es1, es2) = (terms.spine(a).to_vec(), terms.spine(b).to_vec());
            push_spines(tc, stack, &es1, &es2)
        }
        (Term::Def(f, _), Term::Def(g, _)) if f == g => {
            let (es1, es2) = (terms.spine(a).to_vec(), terms.spine(b).to_vec());
            push_spines(tc, stack, &es1, &es2)
        }
        (Term::MetaV(x, _), Term::MetaV(y, _)) if x == y => {
            let (es1, es2) = (terms.spine(a).to_vec(), terms.spine(b).to_vec());
            push_spines(tc, stack, &es1, &es2)
        }
        (Term::Lit(l), Term::Lit(m)) => l == m || terms.literal(l) == terms.literal(m),
        (Term::Lam(i1, b1), Term::Lam(i2, b2)) => {
            if !same_info(tc, i1, i2) {
                false
            } else {
                let (x, y) = abs_bodies(tc, b1.kind, b1.body, b2.kind, b2.body);
                stack.push(Pair::T(x, y));
                true
            }
        }
        (Term::Level(l), Term::Level(m)) => {
            stack.push(Pair::L(l, m));
            true
        }
        (Term::Sort(s), Term::Sort(t)) => {
            stack.push(Pair::S(s, t));
            true
        }
        // `Pi <$$> synEq a a' <**> synEq' b b'`, and `instance SynEq Type`
        // ignores the sort.
        (Term::Pi(d1, c1), Term::Pi(d2, c2)) => {
            stack.push(Pair::D(d1, d2));
            let (x, y) = abs_bodies(tc, c1.kind, c1.body.term, c2.kind, c2.body.term);
            stack.push(Pair::T(x, y));
            true
        }
        (Term::DontCare(u), Term::DontCare(w)) => {
            stack.push(Pair::T(u, w));
            true
        }
        (Term::Dummy(..), Term::Dummy(..)) => true,
        _ => false,
    })
}

/// `instance SynEq (Abs a)` (`SyntacticEquality.hs:236-242`): the bodies to
/// compare.  An `Abs` against a `NoAbs` raises the `NoAbs` body under the
/// binder and carries on:
///
/// ```haskell
/// (Abs   x b, NoAbs x' b') -> ret $ Abs x  <$$> synEq b (raise 1 b')
/// (NoAbs x b, Abs   x' b') -> ret $ Abs x' <$$> synEq (raise 1 b) b'
/// ```
fn abs_bodies(tc: &mut Tc<'_>, k1: AbsKind, b1: TermId, k2: AbsKind, b2: TermId) -> (TermId, TermId) {
    match (k1, k2) {
        (AbsKind::Abs, AbsKind::NoAbs) => {
            (b1, crate::substitute::raise(&mut tc.st.terms, Tier::Scratch, 1, b2))
        }
        (AbsKind::NoAbs, AbsKind::Abs) => {
            (crate::substitute::raise(&mut tc.st.terms, Tier::Scratch, 1, b1), b2)
        }
        _ => (b1, b2),
    }
}

fn same_abs_kind<A>(a: &Abs<A>, b: &Abs<A>) -> bool {
    matches!(
        (a.kind, b.kind),
        (AbsKind::Abs, AbsKind::Abs) | (AbsKind::NoAbs, AbsKind::NoAbs)
    )
}

/// `instance SynEq (Dom a)`: name, finiteness, `ArgInfo` and the type (whose
/// sort is ignored); the tactic is ignored.
fn step_dom(tc: &Tc<'_>, stack: &mut Vec<Pair>, a: DomId, b: DomId) -> bool {
    let (x, y) = (*tc.st.terms.dom(a), *tc.st.terms.dom(b));
    if x.name != y.name || x.is_finite != y.is_finite || !same_info(tc, x.info, y.info) {
        return false;
    }
    stack.push(Pair::T(x.value, y.value));
    true
}

/// `instance SynEq Level`: `Max n vs` against `Max n' vs'`, the constants
/// equal and the summands pairwise.
///
/// # Deviation: the summands are compared as a canonical `levelMax`
///
/// Upstream pairs the two summand lists positionally, so it is sensitive to
/// their order.  A level that reached here through substitution is not
/// canonical (`applySubst` on `Max` does not re-run `levelMax`,
/// `Substitute.hs:996`), and two copies of the same level built along
/// different paths can list the same summands in different orders, or keep a
/// nested `Level` atom on one side that the other has flattened:
/// `ℓ ⊔ (ℓ + 1)` against `(ℓ + 1) ⊔ ℓ`.  On
/// `Cubical.Data.IterativeSets.Base`'s `secEmb` (`Iso-V⁰-Emb .Iso.sec`
/// against `section toEmb fromEmb`) that made every comparison of two copies
/// of the same multi-megabyte proof term fail this walk on a level argument
/// near the root and fall through to comparing them by reduction, which ran
/// out of memory at 4 GB where agda takes 4 s.
///
/// So when the positional pairing does not line up head for head, both sides
/// are put through [`levels::level_max_view`] (flatten nested levels, one
/// summand per atom with its largest offset, ordered, constant dropped if
/// subsumed) after instantiating each atom, and the canonical lists are
/// paired instead.  Two levels with the same canonical view are equal levels
/// (`levelMax` is an identity on the level's meaning), so "equal" is still
/// only answered for a definitional equality; and the positional pairing
/// is kept whenever it lines up, so nothing this walk found equal before is
/// lost.
fn step_level(
    tc: &mut Tc<'_>,
    stack: &mut Vec<Pair>,
    a: LevelId,
    b: LevelId,
) -> TCM<bool> {
    let (x, y) = (tc.st.terms.level(a), tc.st.terms.level(b));
    // The positional pairing, upstream's, when every pair has the same
    // offset and the same head as it stands (a solved meta on one side does
    // not line up, and goes to the canonical pairing, which instantiates).
    // `step_term` instantiates the pushed atoms itself.
    {
        let (ps, qs) = (tc.st.terms.level_plus(a), tc.st.terms.level_plus(b));
        if x.constant == y.constant
            && ps.len() == qs.len()
            && ps.iter().zip(qs).all(|(p, q)| p.n == q.n && same_head(tc, p.atom, q.atom))
        {
            stack.extend(ps.iter().zip(qs).map(|(p, q)| Pair::T(p.atom, q.atom)));
            return Ok(true);
        }
    }
    let ps: Vec<PlusLevel> = tc.st.terms.level_plus(a).to_vec();
    let qs: Vec<PlusLevel> = tc.st.terms.level_plus(b).to_vec();
    // The canonical pairing.
    // Instantiate every atom, flattening a `Level` it is or becomes
    // (`expandTm (Level l) = expandLevel l`), with an explicit worklist; then
    // `levelMax`'s merge and order.
    // An atom that is an application of the builtin `lzero`/`lsuc`/`_⊔_` is
    // read as the level it denotes, as upstream's `levelView'` reads it
    // (`TypeChecking/Level.hs`): `lsuc ℓ` from the source and `ℓ + 1` built
    // by a level computation are the same level.
    let kit = crate::monad::builtin::builtin_level_kit(tc.st);
    let canon = |tc: &mut Tc<'_>, c: u32, ps: &[PlusLevel]| -> TCM<levels::LevelView> {
        let mut c = c;
        let mut flat = Vec::with_capacity(ps.len());
        let mut work: Vec<PlusLevel> = ps.to_vec();
        while let Some(p) = work.pop() {
            let atom = crate::reduce::instantiate(tc, p.atom)?;
            match tc.st.terms.view(atom) {
                Term::Level(inner) => {
                    c = c.max(tc.st.terms.level(inner).constant.saturating_add(p.n));
                    for q in tc.st.terms.level_plus(inner).to_vec() {
                        work.push(PlusLevel { n: q.n.saturating_add(p.n), atom: q.atom });
                    }
                }
                Term::Def(f, _) if kit.as_ref().is_some_and(|k| {
                    f == k.zero_name || f == k.suc_name || f == k.max_name
                }) =>
                {
                    let Some(k) = kit.as_ref() else {
                        return crate::monad::base::impossible();
                    };
                    let args: Option<Vec<TermId>> = tc
                        .st
                        .terms
                        .spine(atom)
                        .iter()
                        .map(|e| match e {
                            Elim::Apply(_, t) => Some(*t),
                            _ => None,
                        })
                        .collect();
                    match (args.as_deref(), f) {
                        (Some([]), f) if f == k.zero_name => c = c.max(p.n),
                        (Some([x]), f) if f == k.suc_name => work.push(PlusLevel {
                            n: p.n.saturating_add(1),
                            atom: *x,
                        }),
                        (Some([x, y]), f) if f == k.max_name => {
                            work.push(PlusLevel { n: p.n, atom: *x });
                            work.push(PlusLevel { n: p.n, atom: *y });
                        }
                        _ => flat.push(PlusLevel { n: p.n, atom }),
                    }
                }
                _ => flat.push(PlusLevel { n: p.n, atom }),
            }
        }
        Ok(levels::level_max_view(&mut tc.st.terms, Tier::Scratch, c, &flat))
    };
    let u = canon(tc, x.constant, &ps)?;
    let v = canon(tc, y.constant, &qs)?;
    if u.constant != v.constant || u.plus.len() != v.plus.len() {
        return Ok(false);
    }
    for (p, q) in u.plus.iter().zip(v.plus.iter()) {
        if p.n != q.n {
            return Ok(false);
        }
        stack.push(Pair::T(p.atom, q.atom));
    }
    Ok(true)
}

/// Whether two instantiated level atoms have the same head, the test for the
/// positional pairing in [`step_level`].
fn same_head(tc: &Tc<'_>, u: TermId, v: TermId) -> bool {
    if super::syntactically_equal(u, v) {
        return true;
    }
    let terms = &tc.st.terms;
    match (terms.term(u), terms.term(v)) {
        (Term::Var(i, _), Term::Var(j, _)) => i == j,
        (Term::Def(f, _), Term::Def(g, _)) => f == g,
        (Term::MetaV(x, _), Term::MetaV(y, _)) => x == y,
        (Term::Con(c, _, _), Term::Con(d, _, _)) => {
            terms.con_head(c).name == terms.con_head(d).name
        }
        (Term::Level(_), Term::Level(_)) => true,
        _ => false,
    }
}


fn step_sort(tc: &mut Tc<'_>, stack: &mut Vec<Pair>, a: SortId, b: SortId) -> TCM<bool> {
    if a == b && !a.is_scratch() {
        return Ok(true);
    }
    let a = crate::reduce::instantiate_sort(tc, a)?;
    let b = crate::reduce::instantiate_sort(tc, b)?;
    if a == b && !a.is_scratch() {
        return Ok(true);
    }
    let terms = &tc.st.terms;
    Ok(match (terms.sort(a), terms.sort(b)) {
        (Sort::Univ(u, l), Sort::Univ(v, m)) if u == v => {
            stack.push(Pair::L(l, m));
            true
        }
        (Sort::PiSort(d1, s1, c1), Sort::PiSort(d2, s2, c2)) => {
            if !same_abs_kind(&c1, &c2) {
                false
            } else {
                stack.push(Pair::D(d1, d2));
                stack.push(Pair::S(s1, s2));
                stack.push(Pair::S(c1.body, c2.body));
                true
            }
        }
        (Sort::FunSort(a1, b1), Sort::FunSort(a2, b2)) => {
            stack.push(Pair::S(a1, a2));
            stack.push(Pair::S(b1, b2));
            true
        }
        (Sort::UnivSort(x), Sort::UnivSort(y)) => {
            stack.push(Pair::S(x, y));
            true
        }
        (Sort::SizeUniv, Sort::SizeUniv)
        | (Sort::LockUniv, Sort::LockUniv)
        | (Sort::LevelUniv, Sort::LevelUniv)
        | (Sort::IntervalUniv, Sort::IntervalUniv)
        | (Sort::DummyS(_), Sort::DummyS(_)) => true,
        (Sort::Inf(u, m), Sort::Inf(v, n)) => u == v && m == n,
        (Sort::MetaS(x, _), Sort::MetaS(y, _)) if x == y => {
            let (es1, es2) = (terms.sort_spine(a).to_vec(), terms.sort_spine(b).to_vec());
            push_spines(tc, stack, &es1, &es2)
        }
        (Sort::DefS(f, _), Sort::DefS(g, _)) if f == g => {
            let (es1, es2) = (terms.sort_spine(a).to_vec(), terms.sort_spine(b).to_vec());
            push_spines(tc, stack, &es1, &es2)
        }
        _ => false,
    })
}
