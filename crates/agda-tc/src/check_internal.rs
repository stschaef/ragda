//! `Agda.TypeChecking.CheckInternal`: a bidirectional type checker for
//! *internal* syntax.
//!
//! | upstream | here |
//! |---|---|
//! | `checkType` | [`check_type`] |
//! | `checkInternal` / `checkInternal'` (`Term`) | [`check_internal`], [`check_internal_term`] |
//! | `checkInternal'` (`Type`), `inferInternal` | [`infer_internal_type`] |
//! | `checkInternal'` (`Sort`/`Level`/`PlusLevel`) | [`infer_internal_sort`], `infer_internal_level` |
//! | `infer` | [`infer`] |
//! | `inferSpine`, `checkSpine` | [`infer_spine`], `check_spine` |
//! | `checkArgInfo`, `checkHiding`, `checkModality` | `check_arg_info` and friends |
//! | `Action`, `defaultAction`, `eraseUnusedAction` | [`Action`] |
//! | `Sort.hs`'s `sortOf` | [`sort_of`] (it has no other caller, and no
//!   meaning outside this checker's `Type` and `Pi` rules) |
//!
//! # This is a checker, not a rubber stamp
//!
//! Everything in here exists to *re-verify* a term that some other part of the
//! checker built — a with-function type that `withFunctionType` assembled by
//! substitution, or a pattern that with-abstraction stripped and whose
//! variables may since have changed type (Agda issue #2998).  A case this
//! module cannot really check must **refuse**, because the alternative is to
//! license exactly the wrong accepts it was written to catch.  Every arm below
//! that cannot be reproduced faithfully raises [`TCErr::NotImplemented`] and
//! says why; none of them falls through to `Ok`.
//!
//! Symmetrically, where upstream deliberately checks *less* than it could —
//! the `Var` rule checks cohesion and polarity but deliberately not relevance
//! or quantity, see the note there — the omission is reproduced, because doing
//! more work here is not free: comparing solves metas, and a checker that
//! solves a meta the elaborator left open has changed the program.
//!
//! # Deviation from the Haskell original: `Action` is an enum
//!
//! Upstream's `Action` is a record of four callbacks, so that the traversal can
//! be reused as a *rewriter*.  Three modules upstream supply a custom callback
//! — `Abstract.hs` (`abstr`), `ReconstructParameters.hs`, and the commented-out
//! `EtaExpand.hs`.  `abstr` is ported as [`Action::Abstract`], whose state
//! lives in `rules::with`, and `reconstruct` as [`Action::Reconstruct`]; with
//! the two actions this module itself names that makes four variants, and the four hooks are methods on the enum.  Behaviour is identical; what is gained is
//! that the hot path is a jump table rather than four boxed closures, and that
//! `Action` is `Copy`.  Adding a third action means adding a variant, which is
//! also where the reader will look for one.
//!
//! # Recursion and budgets
//!
//! The traversal follows the structure of a *term*, which is user-sized, so
//! every recursive entry goes through [`crate::conversion::deeper`] — a
//! `DepthExceeded` error rather than a SIGSEGV.  A depth counter is not a
//! memory bound, though, so [`Ci`] also carries a scratch-arena watermark and
//! refuses once the traversal has allocated more than
//! [`MAX_CHECK_INTERNAL_BYTES`], the same construction
//! `reduce::LiveHeapGuard` and `instance_arguments::_MAX_INSTANCE_SEARCH_BYTES_HISTORY`
//! use one layer up.

use crate::conversion::deeper;
use crate::conversion::sorts::{compare_sort, pi_sort_of, reduce_sort, sort_of_sort};
use crate::monad::base::{pattern_violation, Comparison, TCErr, Tc, TypeError, TCM};
use crate::monad::context::CxEntry;
use crate::monad::state::{Defn, Polarity, Projection};
use crate::syntax_internal::{
    Abs, AbsKind, ArgInfoId, Blocker, ConHeadId, ConInfo, Dom, DomId, Elim, LevelId, NamedNameId,
    PlusLevel, ScratchMark, Sort, SortId, Term, TermId, Tier, Type,
};
use agda_syntax::common::{self, Cohesion, MetaId, Modality, ProjOrigin};
use agda_utils::Symbol;

use crate::syntax_internal::QNameId;

/* -------------------------------------------------------------------------- */
/* Action                                                                     */
/* -------------------------------------------------------------------------- */

/// `Action`: the four hooks `checkInternal'` threads through the traversal.
///
/// See the module header for why this is an enum rather than a record of
/// closures.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Action {
    /// `defaultAction`: change nothing.
    Default,
    /// `eraseUnusedAction`: replace every argument in a `Nonvariant` position
    /// of a `Def` by `DontCare`.
    ///
    /// # No caller, upstream or here
    ///
    /// `eraseUnusedAction` is exported by `CheckInternal.hs` and called by
    /// nothing in Agda 2.9.0.  It is ported because it is half of the `Action`
    /// machinery and because its absence would make the enum look like a
    /// simplification of upstream rather than a transcription of it.  A new
    /// caller needs to know that `postAction` runs *after* the spine has been
    /// checked, so the erasure cannot affect the checking.
    EraseUnused,
    /// `abstractTerm`'s `defaultAction { preAction = abstr }`
    /// (`TypeChecking/Abstract.hs:169`): replace each occurrence of a
    /// constructor with-expression whose type matches by the temporary `hole`;
    /// see [`crate::rules::with::abstract_term`].
    Abstract(crate::rules::with::AbstractHole),
    /// `reconstructAction = defaultAction { postAction = reconstruct }`
    /// (`TypeChecking/ReconstructParameters.hs:73`): put back the dropped
    /// parameters of every constructor and projection application; see
    /// [`crate::reconstruct_parameters`].
    Reconstruct,
}

impl Action {
    /// `preAction`: `defaultAction` and `eraseUnusedAction` leave the term
    /// alone.
    fn pre(self, tc: &mut Tc<'_>, t: Type, v: TermId) -> TCM<TermId> {
        match self {
            Action::Abstract(h) => crate::rules::with::abstr(tc, h, t, v),
            Action::Default | Action::EraseUnused | Action::Reconstruct => Ok(v),
        }
    }

    /// `postAction`.
    fn post(self, tc: &mut Tc<'_>, t: Type, v: TermId) -> TCM<TermId> {
        match self {
            Action::Default | Action::Abstract(_) => Ok(v),
            Action::EraseUnused => erase_unused(tc, v),
            Action::Reconstruct => crate::reconstruct_parameters::reconstruct(tc, t, v),
        }
    }

    /// `modalityAction`: the argument order is `type` then `term`, and both
    /// upstream actions are `\ _ -> id`, i.e. they keep the *term*'s modality.
    fn modality(self, _from_type: &Modality, from_term: &Modality) -> Modality {
        from_term.clone()
    }
}

/// `eraseUnused` (`eraseUnusedAction`'s `postAction`).
fn erase_unused(tc: &mut Tc<'_>, v: TermId) -> TCM<TermId> {
    let Term::Def(f, _) = tc.st.terms.view(v) else {
        return Ok(v);
    };
    let pols: Vec<Polarity> = match tc.st.def_id(f).and_then(|i| crate::opacity::visible_def(tc.st, &tc.env, i)) {
        Some(d) => d.polarity.to_vec(),
        None => return Ok(v),
    };
    if pols.is_empty() {
        return Ok(v);
    }
    let es: Vec<Elim> = tc.st.terms.spine(v).to_vec();
    // `eraseIfNonvariant`: walk the two lists in step; run out of polarities
    // and the rest of the spine is kept.
    let mut out: Vec<Elim> = Vec::with_capacity(es.len());
    for (i, e) in es.iter().enumerate() {
        match pols.get(i) {
            Some(Polarity::Nonvariant) => out.push(dont_care_elim(tc, *e)),
            _ => out.push(*e),
        }
    }
    Ok(tc.st.terms.def(Tier::Scratch, f, &out))
}

/// `fmap dontCare` on an elimination.
fn dont_care_elim(tc: &mut Tc<'_>, e: Elim) -> Elim {
    match e {
        Elim::Apply(ai, t) => Elim::Apply(ai, tc.st.terms.dont_care(Tier::Scratch, t)),
        Elim::Proj(..) => e,
        Elim::IApply(x, y, r) => {
            let x = tc.st.terms.dont_care(Tier::Scratch, x);
            let y = tc.st.terms.dont_care(Tier::Scratch, y);
            let r = tc.st.terms.dont_care(Tier::Scratch, r);
            Elim::IApply(x, y, r)
        }
    }
}

/* -------------------------------------------------------------------------- */
/* The traversal's state                                                      */
/* -------------------------------------------------------------------------- */

/// A traversal of a whole term allocates into the scratch tier at every
/// `absApp`, and `absApp` is called once per binder per spine step.  16 MiB is
/// what `instance_arguments` gives a whole instance search; a `checkInternal`
/// of a with-function type is a much smaller object, but the *pathological*
/// case is a deeply nested normal form, so the ceiling is set at the same order
/// as one `reduce` call's rather than at a search's.
///
/// This is a **memory** bound, deliberately separate from the depth bound
/// [`deeper`] imposes: a term can be shallow and still expand to gigabytes
/// through repeated `absApp`, and a step budget would not notice.
///
/// # Since 2026-11-26: the process's own limit
///
/// The fixed 64 MiB is gone (user decision): cubical's
/// `DistLatticeSheaf.Extension` was refused here where agda checks it.  The
/// traversal's scratch, which is not reclaimed until it ends, is judged
/// against the process's memory limit instead ([`crate::mem_guard`]); with no
/// limit there is no guard, as in `agda`.
const _MAX_CHECK_INTERNAL_BYTES_HISTORY: () = ();

/// The traversal state: the [`Action`] and the memory watermark.
///
/// Threaded explicitly rather than parked in `TCEnv` because the traversal is
/// not re-entrant through anything that would need to see it, and a field on
/// `TCEnv` is a field every other rule pays for.
struct Ci {
    action: Action,
    start: ScratchMark,
    mem: crate::mem_guard::Guard,
}

impl Ci {
    fn new(tc: &Tc<'_>, action: Action) -> Ci {
        Ci {
            action,
            start: tc.st.terms.scratch_mark(),
            mem: crate::mem_guard::Guard::new(),
        }
    }

    /// The byte half of the budget; see [`_MAX_CHECK_INTERNAL_BYTES_HISTORY`].
    fn budget(&mut self, tc: &mut Tc<'_>) -> TCM<()> {
        let held = tc.st.terms.scratch_bytes_since(self.start);
        if self.mem.exceeded(held, held) {
            return Err(TCErr::NotImplemented(
                "checkInternal: traversal exceeded its memory budget",
            ));
        }
        Ok(())
    }
}

/* -------------------------------------------------------------------------- */
/* Entry points                                                               */
/* -------------------------------------------------------------------------- */

/// `checkType t = catchConstraint (CheckType t) $ inferInternal t`.
///
/// # Deviation from the Haskell original: blocking is a rejection
///
/// Upstream wraps the check in `catchConstraint`, which turns a
/// `PatternErr` into a postponed `CheckType` constraint.  Both call sites that
/// matter — `Rules/Def.hs:1223`'s with-function type and
/// `Constraints.hs`'s re-run of that very constraint — are themselves inside
/// `noConstraints`, which raises `UnsolvedConstraints` if anything is left
/// over.  So upstream's behaviour *at the call site* is: blocked means
/// rejected.  This collapses the two steps, which keeps the port from having
/// to add a constraint kind whose only observable effect is the error it
/// eventually produces.  The direction is the safe one — a blocked check is
/// refused, never accepted.
///
/// # Known over-rejection: a with-function type with an unsolved meta
///
/// `test/Fail/Issue2366` is `test (x ∷ y ∷ ys) with []`, whose with-function
/// type carries the element-type meta of the `[]`.  `agda` accepts the type
/// and then rejects the *clause* with `[WithClausePatternMismatch]`, which is
/// the golden; this port's sort comparison comes back `NotLeqSort` instead of
/// blocking on the meta, so the file is refused at exit 86 and the golden is
/// no longer matched.  Measured: removing this call restores
/// `[WithClausePatternMismatch]`, so the fault is in the comparison and not in
/// the ordering — upstream runs `checkType` *before* `buildWithFunction` too
/// (`Rules/Def.hs` 1223 vs 1259).  Net cost is one `test/Fail` case, and the
/// direction is a refusal.  The fix belongs in
/// [`crate::conversion::sorts::compare_sort`], which should postpone on a
/// meta-blocked comparison rather than raise.
pub fn check_type(tc: &mut Tc<'_>, t: Type) -> TCM<()> {
    let mut ci = Ci::new(tc, Action::Default);
    match infer_internal_type(tc, &mut ci, t) {
        Ok(_) => Ok(()),
        Err(TCErr::PatternErr(_)) => generic_error(
            tc,
            "the generated with-function type could not be checked: the check \
             blocked on an unsolved metavariable (Rules/Def.hs's `noConstraints \
             $ checkType withFunType`)",
        ),
        Err(e) => Err(e),
    }
}

/// `checkInternal v cmp t`: re-check that `v : t`.
pub fn check_internal(tc: &mut Tc<'_>, v: TermId, cmp: Comparison, t: Type) -> TCM<()> {
    let mut ci = Ci::new(tc, Action::Default);
    check_internal_term(tc, &mut ci, v, cmp, t).map(|_| ())
}

/// `checkInternal' action v cmp t`, with the action fixed at the entry point.
pub fn check_internal_with(
    tc: &mut Tc<'_>,
    action: Action,
    v: TermId,
    cmp: Comparison,
    t: Type,
) -> TCM<TermId> {
    let mut ci = Ci::new(tc, action);
    check_internal_term(tc, &mut ci, v, cmp, t)
}

/// `instance CheckInternal Type`: `checkInternal' action (El s t) cmp _`.
///
/// This is also `inferInternal` at `Type`, since `TypeOf Type = ()`.
fn infer_internal_type(tc: &mut Tc<'_>, ci: &mut Ci, t: Type) -> TCM<Type> {
    let Type { sort: s, term } = t;
    let s_as_ty = sort_as_type(tc, s);
    let term2 = check_internal_term(tc, ci, term, Comparison::CmpEq, s_as_ty)?;
    // `s' <- sortOf t'`, then `compareSort cmp s' s`.  `cmp` is `CmpEq` at
    // every `inferInternal` entry.
    let s2 = sort_of(tc, term2)?;
    compare_sort(tc, Comparison::CmpEq, s2, s)?;
    Ok(Type {
        sort: s,
        term: term2,
    })
}

/// `infer :: Term -> TCM Type`: the type of a *neutral* term.
///
/// Upstream's non-inferable cases are `__IMPOSSIBLE_VERBOSE__`.  Here they are
/// a refusal: this port reaches `infer` from places upstream does not, and a
/// panic on user input is not an option.
pub fn infer(tc: &mut Tc<'_>, u: TermId) -> TCM<Type> {
    let mut ci = Ci::new(tc, Action::Default);
    match tc.st.terms.view(u) {
        Term::Var(i, _) => {
            let Some(a) = crate::conversion::elims::type_of_bv_shifted(tc, i) else {
                return non_inferable();
            };
            let es: Vec<Elim> = tc.st.terms.spine(u).to_vec();
            let (t, _) = infer_spine(tc, &mut ci, a, &mut Head::new(HeadBase::Var(i)), &es)?;
            Ok(t)
        }
        Term::Def(f, _) => {
            // `whenJustM (isRelevantProjection f) $ \_ -> nonInferable`
            if relevant_projection(tc, f).is_some() {
                return non_inferable();
            }
            let a = crate::conversion::atom::compute_def_head_type(tc, f)?;
            let es: Vec<Elim> = tc.st.terms.spine(u).to_vec();
            let (t, _) = infer_spine(tc, &mut ci, a, &mut Head::new(HeadBase::Def(f)), &es)?;
            Ok(t)
        }
        Term::MetaV(x, _) => {
            let a = crate::meta_vars::meta_type(tc, x)?;
            let es: Vec<Elim> = tc.st.terms.spine(u).to_vec();
            let (t, _) = infer_spine(tc, &mut ci, a, &mut Head::new(HeadBase::MetaV(x)), &es)?;
            Ok(t)
        }
        _ => non_inferable(),
    }
}

fn non_inferable<A>() -> TCM<A> {
    Err(TCErr::NotImplemented(
        "CheckInternal.infer: non-inferable term",
    ))
}

/* -------------------------------------------------------------------------- */
/* The head of a spine                                                        */
/* -------------------------------------------------------------------------- */

/// Upstream's `hd :: Elims -> Term` — the head of the spine, as a function
/// waiting for the eliminations checked so far.
///
/// Here it is the head plus the prefix of the spine already consumed, because
/// the arena builds an application from a head and a *slice*, and closing over
/// a `Vec` per spine step would allocate once per elimination.
#[derive(Clone, Copy, Debug)]
enum HeadBase {
    Var(u32),
    Def(QNameId),
    Con(ConHeadId, ConInfo),
    MetaV(MetaId),
}

#[derive(Clone, Debug)]
struct Head {
    base: HeadBase,
    /// `hd`'s accumulated argument, i.e. what upstream writes as `hd . (e:)`.
    es: Vec<Elim>,
}

impl Head {
    fn new(base: HeadBase) -> Head {
        Head {
            base,
            es: Vec::new(),
        }
    }
}

/// `hd []`: the head applied to the eliminations consumed so far.
fn head_term(tc: &mut Tc<'_>, h: &Head) -> TermId {
    match h.base {
        HeadBase::Var(i) => tc.st.terms.var(Tier::Scratch, i, &h.es),
        HeadBase::Def(f) => tc.st.terms.def(Tier::Scratch, f, &h.es),
        HeadBase::Con(c, ci) => tc.st.terms.con(Tier::Scratch, c, ci, &h.es),
        HeadBase::MetaV(m) => tc.st.terms.meta_v(Tier::Scratch, m, &h.es),
    }
}

/// `hd es`: the head applied to a whole spine, replacing what it has.
fn head_applied(tc: &mut Tc<'_>, h: &Head, es: &[Elim]) -> TermId {
    match h.base {
        HeadBase::Var(i) => tc.st.terms.var(Tier::Scratch, i, es),
        HeadBase::Def(f) => tc.st.terms.def(Tier::Scratch, f, es),
        HeadBase::Con(c, ci) => tc.st.terms.con(Tier::Scratch, c, ci, es),
        HeadBase::MetaV(m) => tc.st.terms.meta_v(Tier::Scratch, m, es),
    }
}

/* -------------------------------------------------------------------------- */
/* instance CheckInternal Term                                                */
/* -------------------------------------------------------------------------- */

/// `checkInternal' :: Action -> Term -> Comparison -> Type -> TCM Term`.
fn check_internal_term(
    tc: &mut Tc<'_>,
    ci: &mut Ci,
    v: TermId,
    cmp: Comparison,
    t: Type,
) -> TCM<TermId> {
    ci.budget(tc)?;
    deeper(tc, "CheckInternal.checkInternal", |tc| {
        // `v <- elimViewAction action =<< preAction action t v`
        let v = ci.action.pre(tc, t, v)?;
        let v = elim_view(tc, v)?;
        let out = check_internal_go(tc, ci, v, cmp, t)?;
        ci.action.post(tc, t, out)
    })
}

fn check_internal_go(
    tc: &mut Tc<'_>,
    ci: &mut Ci,
    v: TermId,
    cmp: Comparison,
    t: Type,
) -> TCM<TermId> {
    match tc.st.terms.view(v) {
        Term::Var(i, _) => {
            let Some(d) = crate::conversion::elims::dom_of_bv(tc, i) else {
                return Err(TCErr::NotImplemented(
                    "checkInternal: de Bruijn index out of range",
                ));
            };
            check_variable_usable(tc, i, d)?;
            // `unDom d`, raised to the current context: the entry is stored
            // relative to its own position.
            let Some(a) = crate::conversion::elims::type_of_bv_shifted(tc, i) else {
                return Err(TCErr::NotImplemented(
                    "checkInternal: de Bruijn index out of range",
                ));
            };
            let es: Vec<Elim> = tc.st.terms.spine(v).to_vec();
            check_spine(tc, ci, a, &mut Head::new(HeadBase::Var(i)), &es, cmp, t)
        }

        Term::Def(f, _) => {
            // `f` is not projection(-like) here: `elimView` has already turned
            // any prefix projection into a `Proj` elimination.
            let a = crate::conversion::atom::compute_def_head_type(tc, f)?;
            let es: Vec<Elim> = tc.st.terms.spine(v).to_vec();
            check_spine(tc, ci, a, &mut Head::new(HeadBase::Def(f)), &es, cmp, t)
        }

        Term::MetaV(x, _) => {
            // Meta instantiations are assumed to be well typed.
            let a = crate::meta_vars::meta_type(tc, x)?;
            let es: Vec<Elim> = tc.st.terms.spine(v).to_vec();
            check_spine(tc, ci, a, &mut Head::new(HeadBase::MetaV(x)), &es, cmp, t)
        }

        Term::Con(c, cinfo, _) => {
            let vs: Vec<Elim> = tc.st.terms.spine(v).to_vec();
            check_con(tc, ci, c, cinfo, &vs, cmp, t)
        }

        Term::Lit(l) => {
            let lit = tc.st.terms.literal(l).into_owned();
            let lt = crate::rules::term::lit_type(tc, &lit)?;
            crate::conversion::compare_type(tc, cmp, lt, t)?;
            Ok(v)
        }

        Term::Lam(ai, vb) => {
            let (a, b) = should_be_pi_or_path(tc, t)?;
            let dom_info = tc.st.terms.dom(a).info;
            let ai2 = check_arg_info(tc, ci, ai, dom_info)?;
            // `suggests [Suggestion vb, Suggestion b]`
            let name = suggest(tc, vb.name, b.name);
            let body = open_abs(tc, vb);
            let cod = crate::conversion::open_abs_type(tc, b);
            let entry = CxEntry { name, dom: a };
            let body2 = crate::rules::add_context_var(tc, None, entry, |tc| {
                check_internal_term(tc, ci, body, cmp, cod)
            })?;
            Ok(tc.st.terms.lam(Tier::Scratch, ai2, Abs::abs(vb.name, body2)))
        }

        Term::Pi(a, b) => check_pi(tc, ci, v, a, b, cmp, t),

        Term::Sort(s) => {
            let s2 = infer_internal_sort(tc, ci, s)?;
            // `s' <- inferUnivSort s`
            let s3 = sort_of_sort(tc, s2)?;
            let s4 = should_be_sort(tc, t)?;
            compare_sort(tc, cmp, s3, s4)?;
            Ok(tc.st.terms.sort_term(Tier::Scratch, s2))
        }

        Term::Level(l) => {
            let l2 = infer_internal_level(tc, ci, l)?;
            let lt = crate::conversion::levels::level_type_pub(tc);
            crate::conversion::compare_type(tc, cmp, lt, t)?;
            Ok(tc.st.terms.level_term(Tier::Scratch, l2))
        }

        Term::DontCare(u) => {
            let u2 = check_internal_term(tc, ci, u, cmp, t)?;
            Ok(tc.st.terms.dont_care(Tier::Scratch, u2))
        }

        // Jesper, 2023-02-23: these can appear because of eta-expansion of
        // records with irrelevant fields.  Upstream returns the term unchanged
        // (the `__IMPOSSIBLE_VERBOSE__` is commented out).
        Term::Dummy(..) => Ok(v),
    }
}

/// The `Con` arm: `fullyApplyCon c vs t $ \ _d _dt _pars a vs' tel t -> …`.
fn check_con(
    tc: &mut Tc<'_>,
    ci: &mut Ci,
    c: ConHeadId,
    cinfo: ConInfo,
    vs: &[Elim],
    cmp: Comparison,
    t: Type,
) -> TCM<TermId> {
    // `(TelV tel t, boundary) <- telViewPathBoundary t0` (`Datatypes.hs:169`):
    // a path constructor's application at its path type is completed with an
    // `IApply` per peeled path, carrying the boundary
    // (`teleElims tel boundary` below).  Unlike upstream's, this view
    // reduces as it goes; a type that only *reduces* to a `Pi` is peeled
    // here and was not before, which can only let `checkSpine` see more.
    let (tel, target, boundary) =
        crate::rules::lhs::tel_view_up_to_path_boundary(tc, usize::MAX, t)?;
    let n_tel = tel.len();

    let entries: Vec<crate::syntax_internal::TeleEntry> = tel.entries.to_vec();
    let vs_owned: Vec<Elim> = vs.to_vec();
    crate::rules::data::add_context_tele_anon(tc, &entries, move |tc| {
        let target = crate::conversion::elims::abort_if_blocked(tc, target)?;
        if crate::monad::builtin::path_view(tc, target).is_path_type() {
            return Err(TCErr::NotImplemented(
                "checkInternal: constructor at a path type (telViewPathBoundary)",
            ));
        }
        let Some((_d, _pars, a)) = crate::rules::lhs::fully_applied_con_type(tc, c, target)? else {
            // Upstream: `typeError $ ConstructorDoesNotTargetGivenType`.
            return generic_error(
                tc,
                "checkInternal: the constructor does not target the given type",
            );
        };

        // `raise (size tel) vs ++ teleElims tel boundary`
        let n = n_tel as u32;
        let mut vs2: Vec<Elim> = Vec::with_capacity(vs_owned.len() + n_tel);
        if n == 0 {
            vs2.extend_from_slice(&vs_owned);
        } else {
            let rho = crate::substitute::raise_s(&mut tc.st.terms, n);
            for e in &vs_owned {
                vs2.push(crate::substitute::apply_subst_elim(
                    &mut tc.st.terms,
                    Tier::Scratch,
                    rho,
                    *e,
                ));
            }
            // `teleElims tel boundary`: `IApply t u (var i)` where the
            // boundary has `i`, `Apply` elsewhere.
            let args = crate::telescope::tele_args(&mut tc.st.terms, Tier::Scratch, &tel);
            for (k, e) in args.into_iter().enumerate() {
                let i = (n_tel - 1 - k) as u32;
                match (e, boundary.iter().find(|(j, _, _)| *j == i)) {
                    (Elim::Apply(_, p), Some((_, x, y))) => vs2.push(Elim::IApply(*x, *y, p)),
                    (e, _) => vs2.push(e),
                }
            }
        }

        let checked = check_spine(
            tc,
            ci,
            a,
            &mut Head::new(HeadBase::Con(c, cinfo)),
            &vs2,
            cmp,
            target,
        )?;
        let Term::Con(c2, ci2, _) = tc.st.terms.view(checked) else {
            return crate::monad::base::impossible();
        };
        // "Strip away the extra arguments", then strengthen past `tel`.
        let es2: Vec<Elim> = tc.st.terms.spine(checked).to_vec();
        let kept: Vec<Elim> = es2.into_iter().take(vs_owned.len()).collect();
        let out = tc.st.terms.con(Tier::Scratch, c2, ci2, &kept);
        if n == 0 {
            return Ok(out);
        }
        let rho = crate::substitute::strengthen_s(
            &mut tc.st.terms,
            n,
            crate::syntax_internal::SubstId::ID,
        );
        Ok(crate::substitute::apply_subst_term(
            &mut tc.st.terms,
            Tier::Scratch,
            rho,
            out,
        ))
    })
}

/// The `Pi` arm.
fn check_pi(
    tc: &mut Tc<'_>,
    ci: &mut Ci,
    v: TermId,
    a: DomId,
    b: Abs<Type>,
    cmp: Comparison,
    t: Type,
) -> TCM<TermId> {
    let s = should_be_sort(tc, t)?;
    // `when (s == SizeUniv) $ typeError $ FunctionTypeInSizeUniv v`
    if matches!(tc.st.terms.view_sort(s), Sort::SizeUniv) {
        return generic_error(tc, "a function type cannot be in SizeUniv");
    }

    let dom = tc.st.terms.dom(a).clone();
    let Some(sa) = dom.sort else {
        return Err(TCErr::NotImplemented(
            "checkInternal: a Pi domain that carries no sort",
        ));
    };
    let sb = b.body.sort;

    // `optExperimentalIrrelevance` and `optPolarity` both rewrite the context
    // before the recursive calls.  Neither option is ported, and both are off
    // by default upstream; the guard below is what makes the omission safe
    // rather than silent — see `refuse_if_modal`.
    refuse_if_modal(tc, &dom)?;

    // `a <- mkDom <$> checkInternal' action (unEl (unDom a)) CmpLeq (sort sa)`
    let sa_ty = sort_as_type(tc, sa);
    let dom_term = check_internal_term(tc, ci, dom.value, Comparison::CmpLeq, sa_ty)?;
    let a2 = tc.st.terms.alloc_dom(
        Tier::Scratch,
        Dom {
            value: dom_term,
            ..dom.clone()
        },
    );

    // `v' <- goInside $ Pi a . mkRng <$> checkInternal' action (unEl (unAbs b)) CmpLeq (sort sb)`
    //
    // `goInside` is `addContext (absName b, a)` for an `Abs` and the identity
    // for a `NoAbs` — the `NoAbs` is preserved, exactly as upstream's comment
    // says, because the codomain of a `NoAbs` lives in the *outer* context.
    //
    // The `a` it binds is the **original** domain: upstream's `let goInside`
    // (`CheckInternal.hs:203`) closes over the `a` the `Pi` was matched on,
    // before `a <- mkDom <$> checkInternal' …` (`:208`) shadows it with the
    // rebuilt one.  The rebuilt domain is in `elimView` form, where a lone
    // projection-like function `f` is `λ r → r .f`
    // (`LoneProjectionLikeToLambda`) — a postfix application that does not
    // reduce.  With it in the context, the type of a variable
    // `p : Any (P ∘′ toPair) t` no longer converted with `Any (λ kx → P
    // (key kx , value kx)) t`: `kx .toPair .proj₁` against `kx .key`
    // (stdlib `Data.Tree.AVL.Map.Membership.Propositional.Properties`'
    // `∈ₖᵥ-lookup⁺`, reported [UnequalTerms] from the generated
    // with-function type's `checkType`).
    let sb_ty = sort_as_type(tc, sb);
    let cod_term = match b.kind {
        AbsKind::Abs => {
            let entry = CxEntry {
                name: b.name,
                dom: a,
            };
            crate::rules::add_context_var(tc, None, entry, |tc| {
                check_internal_term(tc, ci, b.body.term, Comparison::CmpLeq, sb_ty)
            })?
        }
        AbsKind::NoAbs => check_internal_term(tc, ci, b.body.term, Comparison::CmpLeq, sb_ty)?,
    };
    let cod = Abs {
        name: b.name,
        kind: b.kind,
        body: Type {
            sort: sb,
            term: cod_term,
        },
    };
    let v2 = tc.st.terms.pi(Tier::Scratch, a2, cod);

    // Agda #6205: the sort is computed from `v`, not `v'`, since `v'` might
    // not be valid syntax after an `Action` has rewritten it.
    let s2 = sort_of(tc, v)?;
    compare_sort(tc, cmp, s2, s)?;
    Ok(v2)
}

/* -------------------------------------------------------------------------- */
/* Spines                                                                     */
/* -------------------------------------------------------------------------- */

/// `checkSpine action a hd es cmp t`.
fn check_spine(
    tc: &mut Tc<'_>,
    ci: &mut Ci,
    a: Type,
    hd: &mut Head,
    es: &[Elim],
    cmp: Comparison,
    t: Type,
) -> TCM<TermId> {
    // `return $ hd es'` uses the head `checkSpine` was *given*: the `hd'`
    // that `inferSpine` switches to after a projection-like `Proj` is local
    // to its loop.  So the base is saved before the walk mutates it.
    let base = hd.base;
    let (t2, es2) = infer_spine(tc, ci, a, hd, es)?;
    // `coerceSize cmp (hd es) t' t` (`CheckInternal.hs:362`).  The *term*
    // upstream passes is `hd es`, built from the eliminations that came in
    // rather than from the ones the `Action` produced; only the sized-types
    // path reads it.
    if crate::sized_types::sized_types_option(tc) {
        let v = head_applied(tc, &Head::new(base), es);
        crate::sized_types::coerce_size(tc, cmp, v, t2, t)?;
    } else {
        crate::conversion::compare_type(tc, cmp, t2, t)?;
    }
    Ok(head_applied(tc, &Head::new(base), &es2))
}

/// `checkInternal' action es cmp (a , Def d)` at `Elims`
/// (`CheckInternal.hs:279`): `snd <$> inferSpine action a (Def d) es`.
pub(crate) fn infer_spine_def_with(
    tc: &mut Tc<'_>,
    action: Action,
    a: Type,
    d: QNameId,
    es: &[Elim],
) -> TCM<Vec<Elim>> {
    let mut ci = Ci::new(tc, action);
    let (_, es2) = infer_spine(tc, &mut ci, a, &mut Head::new(HeadBase::Def(d)), es)?;
    Ok(es2)
}

/// `inferSpine action t hd es`: check that `es` eliminates `hd [] : t`, and
/// return the target type together with the transformed eliminations.
fn infer_spine(
    tc: &mut Tc<'_>,
    ci: &mut Ci,
    t: Type,
    hd: &mut Head,
    es: &[Elim],
) -> TCM<(Type, Vec<Elim>)> {
    // Iterative, not recursive: a spine is user-sized (`f a b c …`) and the
    // loop is upstream's `loop` verbatim.  The recursion that remains is into
    // each *argument*, which is guarded by `deeper` in `check_internal_term`.
    let mut t = t;
    let mut acc: Vec<Elim> = Vec::with_capacity(es.len());
    for e in es {
        ci.budget(tc)?;
        match *e {
            Elim::IApply(x, y, r) => {
                let (a, b) = should_be_path(tc, t)?;
                let adom = tc.st.terms.dom(a).clone();
                let Some(asort) = adom.sort else {
                    return Err(TCErr::NotImplemented(
                        "checkInternal: a path domain that carries no sort",
                    ));
                };
                let aty = Type {
                    sort: asort,
                    term: adom.value,
                };
                let r2 = check_internal_term(tc, ci, r, Comparison::CmpLeq, aty)?;
                let Some(izero) =
                    crate::monad::builtin::get_builtin(tc.st, agda_syntax::builtin::BuiltinId::BuiltinIZero)
                else {
                    return Err(TCErr::NotImplemented(
                        "checkInternal: IApply without BUILTIN IZERO",
                    ));
                };
                let Some(ione) =
                    crate::monad::builtin::get_builtin(tc.st, agda_syntax::builtin::BuiltinId::BuiltinIOne)
                else {
                    return Err(TCErr::NotImplemented(
                        "checkInternal: IApply without BUILTIN IONE",
                    ));
                };
                let b0 = crate::substitute::abs_app_ty(&mut tc.st.terms, Tier::Scratch, b, izero);
                let b1 = crate::substitute::abs_app_ty(&mut tc.st.terms, Tier::Scratch, b, ione);
                let x2 = check_internal_term(tc, ci, x, Comparison::CmpLeq, b0)?;
                let y2 = check_internal_term(tc, ci, y, Comparison::CmpLeq, b1)?;
                acc.push(Elim::IApply(x2, y2, r2));
                t = crate::substitute::abs_app_ty(&mut tc.st.terms, Tier::Scratch, b, r);
                hd.es.push(*e);
            }

            Elim::Apply(ai, u) => {
                let (a, b) = should_be_pi(tc, t)?;
                let adom = tc.st.terms.dom(a).clone();
                let ai2 = check_arg_info(tc, ci, ai, adom.info)?;
                let Some(asort) = adom.sort else {
                    return Err(TCErr::NotImplemented(
                        "checkInternal: a Pi domain that carries no sort",
                    ));
                };
                let aty = Type {
                    sort: asort,
                    term: adom.value,
                };
                // `applyDomToContext a $ …`
                refuse_if_modal(tc, &adom)?;
                let u2 = crate::rules::modality::apply_dom_to_context(tc, a, |tc| {
                    check_internal_term(tc, ci, u, Comparison::CmpLeq, aty)
                })?;
                acc.push(Elim::Apply(ai2, u2));
                t = crate::substitute::abs_app_ty(&mut tc.st.terms, Tier::Scratch, b, u);
                hd.es.push(*e);
            }

            Elim::Proj(o, f) => {
                let self_ = head_term(tc, hd);
                t = should_be_projectible(tc, self_, t, o, f)?;
                // Jesper, issue #8336: turn projection-like functions back
                // into `Def`s (`CheckInternal.hs:327`):
                //
                // ```haskell
                // let hd' = if isProperProjection_ proj then hd . (e:)
                //           else Def f . (Apply (projFromType proj $> hd []) :)
                // ```
                acc.push(*e);
                let proper = relevant_projection(tc, f)
                    .map_or(true, |p| p.orig.is_some() && p.index > 0);
                if proper {
                    hd.es.push(*e);
                } else {
                    let Some(info) = crate::projection_like::proj_arg_info_of(tc, f) else {
                        return Err(TCErr::NotImplemented(
                            "checkInternal: a projection-like function whose type has \
                             fewer domains than projIndex",
                        ));
                    };
                    *hd = Head {
                        base: HeadBase::Def(f),
                        es: vec![Elim::Apply(info, self_)],
                    };
                }
            }
        }
    }
    Ok((t, acc))
}

/* -------------------------------------------------------------------------- */
/* ArgInfo                                                                    */
/* -------------------------------------------------------------------------- */

/// `checkArgInfo action ai ai'`: `ai` comes from the term, `ai'` from the type.
fn check_arg_info(
    tc: &mut Tc<'_>,
    ci: &mut Ci,
    ai: ArgInfoId,
    ai_ty: ArgInfoId,
) -> TCM<ArgInfoId> {
    let from_term = tc.st.terms.arg_info(ai).clone();
    let from_type = tc.st.terms.arg_info(ai_ty).clone();

    // `checkHiding (getHiding ai) (getHiding ai')`
    if !common::same_hiding(&from_term.hiding, &from_type.hiding) {
        return generic_error(tc, "checkInternal: hiding mismatch");
    }

    // `checkModality action (getModality ai) (getModality ai')`
    let m = check_modality(tc, ci, &from_term.modality, &from_type.modality)?;
    let mut out = from_term;
    out.modality = m;
    Ok(tc.st.terms.intern_arg_info(out))
}

/// `checkModality action mod mod'`: `mod` from the term, `mod'` from the type.
///
/// Upstream's argument names are the other way round from its comment; the
/// comparison is symmetric (`sameModality`) and the *result* is
/// `modalityAction action mod' mod`, i.e. "type, then term".
fn check_modality(
    tc: &mut Tc<'_>,
    ci: &mut Ci,
    from_term: &Modality,
    from_type: &Modality,
) -> TCM<Modality> {
    if !tc.st.policy().modalities {
        // Modalities switched off by policy: the guard is vacuous.
        return Ok(ci.action.modality(from_type, from_term));
    }
    if !common::same_modality(from_term, from_type) {
        if !common::same_relevance(&from_term.relevance, &from_type.relevance) {
            return generic_error(tc, "checkInternal: relevance mismatch");
        }
        if !common::same_quantity(&from_term.quantity, &from_type.quantity) {
            return generic_error(tc, "checkInternal: quantity mismatch");
        }
        // Upstream is `__IMPOSSIBLE__` here ("add more cases when adding new
        // modalities").  Cohesion and polarity are new modalities that
        // `sameModality` compares and the two arms above do not, so this is
        // reachable in the port exactly when it is reachable upstream; refuse
        // rather than accept a mismatch nobody named.
        return generic_error(tc, "checkInternal: modality mismatch");
    }
    Ok(ci.action.modality(from_type, from_term))
}

/* -------------------------------------------------------------------------- */
/* instance CheckInternal Sort / Level / PlusLevel                            */
/* -------------------------------------------------------------------------- */

/// `inferInternal s`: check a sort on its own, at the default action.
pub fn infer_sort(tc: &mut Tc<'_>, s: SortId) -> TCM<SortId> {
    let mut ci = Ci::new(tc, Action::Default);
    infer_internal_sort(tc, &mut ci, s)
}

/// `checkSolutionForMeta`'s `IsSort` arm (`MetaVars.hs:1463-1468`): the
/// solution `v` of a sort meta must be a sort, and that sort is checked.
///
/// ```haskell
/// s <- shouldBeSort (El __DUMMY_SORT__ v)
/// inferInternal s
/// ```
pub fn infer_sort_solution(tc: &mut Tc<'_>, v: TermId) -> TCM<()> {
    let s = solution_sort(tc, v)?;
    infer_sort(tc, s).map(|_| ())
}

/// `shouldBeSort (El __DUMMY_SORT__ v)`, the first half of
/// [`infer_sort_solution`].
pub fn solution_sort(tc: &mut Tc<'_>, v: TermId) -> TCM<SortId> {
    let dummy = tc
        .st
        .terms
        .dummy_s(Tier::Scratch, agda_utils::intern("checkSolutionForMeta"));
    should_be_sort(tc, Type { sort: dummy, term: v })
}

/// `checkInternal s cmp ()`: the `Sort` instance takes a [`Comparison`] and
/// ignores it (`TypeOf Sort = ()`), so this is [`infer_sort`] with the
/// upstream signature spelled out, for a caller that has a `cmp` to hand.
pub fn check_sort(tc: &mut Tc<'_>, s: SortId, _cmp: Comparison) -> TCM<SortId> {
    infer_sort(tc, s)
}

/// `checkInternal' action s cmp _` at `Sort`, i.e. `inferInternal` at `Sort`.
fn infer_internal_sort(tc: &mut Tc<'_>, ci: &mut Ci, s: SortId) -> TCM<SortId> {
    ci.budget(tc)?;
    deeper(tc, "CheckInternal.inferInternal(Sort)", |tc| {
        match tc.st.terms.view_sort(s) {
            Sort::Univ(u, l) => {
                let l2 = infer_internal_level(tc, ci, l)?;
                Ok(tc.st.terms.univ_sort(Tier::Scratch, u, l2))
            }
            Sort::Inf(..)
            | Sort::SizeUniv
            | Sort::LockUniv
            | Sort::LevelUniv
            | Sort::IntervalUniv => Ok(s),

            Sort::PiSort(dom, s1, s2) => {
                let d = tc.st.terms.dom(dom).clone();
                let s1b = infer_internal_sort(tc, ci, s1)?;
                let s1_ty = sort_as_type(tc, s1b);
                let a2 = check_internal_term(tc, ci, d.value, Comparison::CmpLeq, s1_ty)?;
                let dom2 = tc.st.terms.alloc_dom(
                    Tier::Scratch,
                    Dom {
                        value: a2,
                        sort: Some(s1b),
                        ..d
                    },
                );
                // `mapAbstraction (El s1' <$> dom') (inferInternal' action) s2`
                let s2b = match s2.kind {
                    AbsKind::Abs => {
                        let entry = CxEntry {
                            name: s2.name,
                            dom: dom2,
                        };
                        crate::rules::add_context_var(tc, None, entry, |tc| {
                            infer_internal_sort(tc, ci, s2.body)
                        })?
                    }
                    AbsKind::NoAbs => infer_internal_sort(tc, ci, s2.body)?,
                };
                Ok(tc.st.terms.pi_sort(
                    Tier::Scratch,
                    dom2,
                    s1b,
                    Abs {
                        name: s2.name,
                        kind: s2.kind,
                        body: s2b,
                    },
                ))
            }

            Sort::FunSort(s1, s2) => {
                let s1b = infer_internal_sort(tc, ci, s1)?;
                let s2b = infer_internal_sort(tc, ci, s2)?;
                Ok(tc.st.terms.fun_sort(Tier::Scratch, s1b, s2b))
            }

            Sort::UnivSort(s1) => {
                let s1b = infer_internal_sort(tc, ci, s1)?;
                Ok(tc.st.terms.univ_sort_of(Tier::Scratch, s1b))
            }

            Sort::MetaS(x, _) => {
                // Sort meta instantiations are assumed well formed; the spine
                // is still checked against the meta's type.
                let a = crate::meta_vars::meta_type(tc, x)?;
                let es: Vec<Elim> = tc.st.terms.view_sort_spine(s).to_vec();
                let (_, es2) =
                    infer_spine(tc, ci, a, &mut Head::new(HeadBase::MetaV(x)), &es)?;
                Ok(tc.st.terms.meta_s(Tier::Scratch, x, &es2))
            }

            Sort::DefS(d, _) => {
                // Upstream reads `defType` here, which is the wrong head type
                // for a parameter-dropped spine; refuse rather than walk it.
                if crate::projection_like::drops_parameters(tc, d) {
                    return Err(TCErr::NotImplemented(
                        "checkInternal: a DefS sort headed by a projection-like function",
                    ));
                }
                let a = crate::conversion::atom::compute_def_head_type(tc, d)?;
                let es: Vec<Elim> = tc.st.terms.view_sort_spine(s).to_vec();
                let (_, es2) = infer_spine(tc, ci, a, &mut Head::new(HeadBase::Def(d)), &es)?;
                Ok(tc.st.terms.def_s(Tier::Scratch, d, &es2))
            }

            // Upstream: `__IMPOSSIBLE_VERBOSE__`.
            Sort::DummyS(_) => Err(TCErr::NotImplemented(
                "checkInternal: a dummy sort reached the internal checker",
            )),
        }
    })
}

/// `instance CheckInternal Level` and `instance CheckInternal PlusLevel`,
/// fused: `Max n ls` checks each atom against `Level`.
fn infer_internal_level(tc: &mut Tc<'_>, ci: &mut Ci, l: LevelId) -> TCM<LevelId> {
    let lv = tc.st.terms.level(l);
    // The level's own tier: a persistent level's summands read through the
    // scratch slab were whatever scratch happened to sit at that index.
    let ps: Vec<PlusLevel> = tc.st.terms.level_plus(l).to_vec();
    if ps.is_empty() {
        return Ok(l);
    }
    let lvl = crate::conversion::levels::level_type_pub(tc);
    let mut out: Vec<PlusLevel> = Vec::with_capacity(ps.len());
    for p in ps {
        let atom = check_internal_term(tc, ci, p.atom, Comparison::CmpLeq, lvl)?;
        out.push(PlusLevel { n: p.n, atom });
    }
    Ok(tc.st.terms.max_level(Tier::Scratch, lv.constant, &out))
}

/* -------------------------------------------------------------------------- */
/* Sort.hs's sortOf                                                           */
/* -------------------------------------------------------------------------- */

/// `sortOf`: reconstruct the sort of a term.
///
/// **Precondition**, as upstream: the term is a well-sorted *type*.  Upstream
/// makes every other case `__IMPOSSIBLE__`; here they refuse, since this port
/// can reach `sortOf` from a with-function type that another part of the
/// checker assembled and that may be ill-formed in ways upstream's cannot.
pub fn sort_of(tc: &mut Tc<'_>, t: TermId) -> TCM<SortId> {
    let t = elim_view(tc, t)?;
    deeper(tc, "CheckInternal.sortOf", |tc| match tc.st.terms.view(t) {
        Term::Pi(adom, b) => {
            let d = tc.st.terms.dom(adom).clone();
            let sa = sort_of(tc, d.value)?;
            // `mapAbstraction adom (sortOf . unEl) b`
            let sb = match b.kind {
                AbsKind::Abs => {
                    let entry = CxEntry {
                        name: b.name,
                        dom: adom,
                    };
                    crate::rules::add_context_var(tc, None, entry, |tc| sort_of(tc, b.body.term))?
                }
                AbsKind::NoAbs => sort_of(tc, b.body.term)?,
            };
            let cod = Abs {
                name: b.name,
                kind: b.kind,
                body: sb,
            };
            // `piSortM`: the computed sort when it computes, the stuck
            // `PiSort` node otherwise — upstream adds a constraint and returns
            // the same node.
            Ok(pi_sort_of(tc, Tier::Scratch, sa, cod)
                .unwrap_or_else(|_| tc.st.terms.pi_sort(Tier::Scratch, adom, sa, cod)))
        }
        Term::Sort(s) => Ok(crate::rules::term::univ_sort(tc, s)),
        Term::Var(i, _) => {
            let Some(a) = crate::conversion::elims::type_of_bv_shifted(tc, i) else {
                return Err(TCErr::NotImplemented("sortOf: index out of range"));
            };
            let es: Vec<Elim> = tc.st.terms.spine(t).to_vec();
            sort_of_e(tc, a, &mut Head::new(HeadBase::Var(i)), &es)
        }
        Term::Def(f, _) => {
            let a = crate::conversion::atom::compute_def_head_type(tc, f)?;
            let es: Vec<Elim> = tc.st.terms.spine(t).to_vec();
            sort_of_e(tc, a, &mut Head::new(HeadBase::Def(f)), &es)
        }
        Term::MetaV(x, _) => {
            let a = crate::meta_vars::meta_type(tc, x)?;
            let es: Vec<Elim> = tc.st.terms.spine(t).to_vec();
            sort_of_e(tc, a, &mut Head::new(HeadBase::MetaV(x)), &es)
        }
        _ => Err(TCErr::NotImplemented(
            "sortOf: the term is not a type (Lam/Con/Lit/Level/DontCare/Dummy)",
        )),
    })
}

/// `sortOfE a hd es`.
fn sort_of_e(tc: &mut Tc<'_>, a: Type, hd: &mut Head, es: &[Elim]) -> TCM<SortId> {
    let mut a = a;
    for e in es {
        let ab = crate::reduce::whnf(tc, a.term)?;
        let blocker = ab.blocker();
        let head = *ab.value();
        let asort = reduce_sort(tc, a.sort)?.ignore();
        let a2 = Type {
            sort: asort,
            term: head,
        };
        match *e {
            Elim::Apply(_, v) => {
                let Term::Pi(_, c) = tc.st.terms.view(head) else {
                    return sort_of_e_fallback(tc, blocker);
                };
                a = crate::substitute::abs_app_ty(&mut tc.st.terms, Tier::Scratch, c, v);
                hd.es.push(*e);
            }
            Elim::Proj(o, f) => {
                let Term::Def(..) = tc.st.terms.view(head) else {
                    return sort_of_e_fallback(tc, blocker);
                };
                let self_ = head_term(tc, hd);
                let Some(ft) = crate::conversion::elims::def_type_at(tc, f, a2)? else {
                    return sort_of_e_fallback(tc, blocker);
                };
                let Term::Pi(_, c) = tc.st.terms.view(ft.term) else {
                    return sort_of_e_fallback(tc, blocker);
                };
                a = crate::substitute::abs_app_ty(&mut tc.st.terms, Tier::Scratch, c, self_);
                let _ = o;
                hd.es.push(*e);
            }
            Elim::IApply(_, _, r) => {
                let pv = crate::monad::builtin::path_view(tc, a2);
                let crate::monad::builtin::PathView::PathType { ty, .. } = pv else {
                    return sort_of_e_fallback(tc, blocker);
                };
                // `c absApp r` where `c` is the path's line: `ty` is
                // `λ i → A i`, so applying it to `r` is a plain application.
                let applied = crate::substitute::apply_elims(
                    &mut tc.st.terms,
                    Tier::Scratch,
                    ty.1,
                    &[Elim::Apply(ty.0, r)],
                );
                // The sort of the fibre is the path's own sort.
                a = Type {
                    sort: a2.sort,
                    term: applied,
                };
                hd.es.push(*e);
            }
        }
    }
    // `sortOfE a hd [] = ifIsSort a return __IMPOSSIBLE__`
    let ab = crate::reduce::whnf(tc, a.term)?;
    let blocker = ab.blocker();
    match tc.st.terms.view(*ab.value()) {
        Term::Sort(s) => Ok(s),
        _ => sort_of_e_fallback(tc, blocker),
    }
}

/// `sortOfE`'s `fallback`: block if the type was blocked, refuse otherwise.
///
/// Upstream's non-blocked branch is `__IMPOSSIBLE__` unless `--rewriting` is
/// on (Agda #5531), in which case it is `patternViolation neverUnblock`.  Both
/// are "cannot answer"; a refusal is the port's spelling of that and is the
/// safe direction for a *checker*.
fn sort_of_e_fallback(tc: &mut Tc<'_>, blocker: Blocker) -> TCM<SortId> {
    if !blocker.is_never() && !blocker.is_always() {
        return pattern_violation(blocker);
    }
    let _ = tc;
    Err(TCErr::NotImplemented(
        "sortOf: the head is not a function/record/path type",
    ))
}

/* -------------------------------------------------------------------------- */
/* Type views                                                                 */
/* -------------------------------------------------------------------------- */

/// `shouldBeSort` (`Sort.hs:175`), via `ifIsSort`.
///
/// Note the subtlety upstream flags: `reduceB`, *not* `abortIfBlocked` — the
/// `yes` branch is taken whenever the type is a sort, blocked or not.
fn should_be_sort(tc: &mut Tc<'_>, t: Type) -> TCM<SortId> {
    let b = crate::reduce::whnf(tc, t.term)?;
    let blocker = b.blocker();
    let head = *b.value();
    if let Term::Sort(s) = tc.st.terms.view(head) {
        return Ok(s);
    }
    if !blocker.is_never() && !blocker.is_always() {
        return pattern_violation(blocker);
    }
    let s = reduce_sort(tc, t.sort)?.ignore();
    let ty = tc.st.terms.promote_ty(Type {
        sort: s,
        term: head,
    });
    crate::rules::type_error(tc, TypeError::ShouldBeASort(ty))
}

/// `shouldBePi` (`Telescope.hs:747`).  `must_be_pi` is the same function.
fn should_be_pi(tc: &mut Tc<'_>, t: Type) -> TCM<(DomId, Abs<Type>)> {
    crate::rules::must_be_pi(tc, t)
}

/// `shouldBePath` (`Telescope.hs:740`): view a type as `PathP A x y` and
/// return the interval domain and the line as a `Dom`/`Abs` pair.
fn should_be_path(tc: &mut Tc<'_>, t: Type) -> TCM<(DomId, Abs<Type>)> {
    let b = crate::reduce::whnf(tc, t.term)?;
    let blocker = b.blocker();
    let head = *b.value();
    let s = reduce_sort(tc, t.sort)?.ignore();
    let red = Type {
        sort: s,
        term: head,
    };
    let pv = crate::monad::builtin::path_view(tc, red);
    let crate::monad::builtin::PathView::PathType { sort, ty, .. } = pv else {
        if !blocker.is_never() && !blocker.is_always() {
            return pattern_violation(blocker);
        }
        return generic_error(tc, "checkInternal: expected a path type");
    };
    // `pathViewAsPi'whnf`: the domain is `I` and the codomain is
    // `λ i → (raise 1 A) i`.
    let Some(interval) =
        crate::monad::builtin::get_builtin(tc.st, agda_syntax::builtin::BuiltinId::BuiltinInterval)
    else {
        return Err(TCErr::NotImplemented(
            "checkInternal: a path type without BUILTIN INTERVAL",
        ));
    };
    let isort = tc
        .st
        .terms
        .nullary_sort(Tier::Scratch, crate::syntax_internal::NodeTag::IntervalUniv);
    let info = tc
        .st
        .terms
        .intern_arg_info(agda_syntax::common::default_arg_info());
    let dom = tc.st.terms.alloc_dom(
        Tier::Scratch,
        Dom {
            info,
            name: NamedNameId::NONE,
            is_finite: false,
            tactic: None,
            sort: Some(isort),
            value: interval,
        },
    );
    // `Abs name $ El (raise 1 s) $ raise 1 (unArg a) `apply` [defaultArg (var 0)]`
    let rho = crate::substitute::raise_s(&mut tc.st.terms, 1);
    let a1 = crate::substitute::apply_subst_term(&mut tc.st.terms, Tier::Scratch, rho, ty.1);
    let s1 = crate::substitute::apply_subst_sort(&mut tc.st.terms, Tier::Scratch, rho, sort);
    let v0 = tc.st.terms.var(Tier::Scratch, 0, &[]);
    let body = crate::substitute::apply_elims(
        &mut tc.st.terms,
        Tier::Scratch,
        a1,
        &[Elim::Apply(info, v0)],
    );
    let name = match tc.st.terms.view(ty.1) {
        Term::Lam(_, b) => b.name,
        _ => agda_utils::intern("i"),
    };
    Ok((
        dom,
        Abs::abs(
            name,
            Type {
                sort: s1,
                term: body,
            },
        ),
    ))
}

/// `shouldBePiOrPath` (`Telescope.hs:754`).
fn should_be_pi_or_path(tc: &mut Tc<'_>, t: Type) -> TCM<(DomId, Abs<Type>)> {
    let b = crate::reduce::whnf(tc, t.term)?;
    let head = *b.value();
    if let Term::Pi(d, c) = tc.st.terms.view(head) {
        return Ok((d, c));
    }
    let s = reduce_sort(tc, t.sort)?.ignore();
    let red = Type {
        sort: s,
        term: head,
    };
    if crate::monad::builtin::path_view(tc, red).is_path_type() {
        return should_be_path(tc, red);
    }
    should_be_pi(tc, t)
}

/// `shouldBeProjectible v t o f` (`Records.hs:367`).
fn should_be_projectible(
    tc: &mut Tc<'_>,
    v: TermId,
    t: Type,
    o: ProjOrigin,
    f: QNameId,
) -> TCM<Type> {
    let t = crate::conversion::elims::abort_if_blocked(tc, t)?;
    match crate::conversion::elims::project_typed(tc, v, t, o, f)? {
        Some((_, ft)) => Ok(ft),
        None => generic_error(tc, "checkInternal: expected a record type"),
    }
}

/* -------------------------------------------------------------------------- */
/* elimView                                                                   */
/* -------------------------------------------------------------------------- */

/// `elimView LoneProjectionLikeToLambda` (`ProjectionLike.hs:171`): bring a
/// prefix projection application into postfix form.
///
/// # What this port can and cannot meet
///
/// `projView` fires on `Def f es` where `f` is a *relevant* projection with
/// `projIndex > 0` — that covers proper record projections and
/// projection-*like* functions alike.  A projection-like function goes to
/// [`crate::projection_like::elim_view`], which is upstream's, reduction
/// included.  A proper projection is elaborated straight into a `Proj`
/// elimination by `application::proj_drop_pars_apply`, so the arms below are
/// there for one met in prefix form; for those, `reduceProjectionLike`'s
/// `onlyReduceProjections $ reduce v` is not reproduced (a proper projection
/// has no clauses in this port, so it would not reduce).
fn elim_view(tc: &mut Tc<'_>, v: TermId) -> TCM<TermId> {
    let Term::Def(f, _) = tc.st.terms.view(v) else {
        return Ok(v);
    };
    let Some(p) = relevant_projection(tc, f) else {
        return Ok(v);
    };
    if p.index == 0 {
        return Ok(v);
    }
    if p.orig.is_none() {
        // A projection-*like* function: upstream's `elimView
        // LoneProjectionLikeToLambda`, `reduceProjectionLike` included
        // (`CheckInternal.hs:71`).
        return crate::projection_like::elim_view(
            tc,
            crate::projection_like::LoneProjectionLike::ToLambda,
            v,
        );
    }
    let es: Vec<Elim> = tc.st.terms.spine(v).to_vec();
    match es.split_first() {
        // `LoneProjectionLike f ai -> Lam ai $ Abs "r" $ Var 0 [Proj ProjPrefix f]`
        None => {
            let info = tc
                .st
                .terms
                .intern_arg_info(agda_syntax::common::default_arg_info());
            let v0 = tc
                .st
                .terms
                .var(Tier::Scratch, 0, &[Elim::Proj(ProjOrigin::ProjPrefix, f)]);
            Ok(tc
                .st
                .terms
                .lam(Tier::Scratch, info, Abs::abs(agda_utils::intern("r"), v0)))
        }
        // `ProjectionView f a es -> elimView a `applyE` (Proj ProjPrefix f : es)`
        Some((Elim::Apply(_, a), rest)) => {
            let a2 = elim_view(tc, *a)?;
            let mut spine: Vec<Elim> = Vec::with_capacity(rest.len() + 1);
            spine.push(Elim::Proj(ProjOrigin::ProjPrefix, f));
            spine.extend_from_slice(rest);
            Ok(crate::substitute::apply_elims(
                &mut tc.st.terms,
                Tier::Scratch,
                a2,
                &spine,
            ))
        }
        // Upstream: `__IMPOSSIBLE__` — a projection cannot be projected, and
        // the principal argument cannot be an interval expression.
        Some(_) => Err(TCErr::NotImplemented(
            "checkInternal: a projection eliminated by a projection",
        )),
    }
}

/// `isRelevantProjection f`.
fn relevant_projection(tc: &Tc<'_>, f: QNameId) -> Option<Projection> {
    let d = tc.st.def_id(f).and_then(|i| tc.st.definition(i))?;
    if common::is_irrelevant(&d.modality) {
        return None;
    }
    let mut def = &d.the_def;
    while let Defn::AbstractDefn(inner) = def {
        def = inner;
    }
    match def {
        Defn::Function(fd) => fd.projection.as_deref().cloned(),
        _ => None,
    }
}

/* -------------------------------------------------------------------------- */
/* Modal guards                                                               */
/* -------------------------------------------------------------------------- */

/// The `Var` rule's two guards.
///
/// ```haskell
/// unless (usableCohesion d) $ typeError $ VariableIsOfUnusableCohesion n (getCohesion d)
/// unless (usablePolarity d) $ typeError $ VariableIsOfUnusablePolarity n (getModalPolarity d)
/// ```
///
/// # Deliberately not checked: relevance and quantity
///
/// Upstream's comment (Lucas, 2022-11-23) says in as many words that only the
/// *pure* modalities are checked here, that the relevance and quantity checks
/// `Rules/Application.hs` performs on a variable *should* also run, and that
/// turning them on "will break stuff that is allowed right now".  Adding them
/// here would make this port reject programs `agda` 2.9.0 accepts, so the
/// omission is reproduced.
fn check_variable_usable(tc: &mut Tc<'_>, i: u32, d: DomId) -> TCM<()> {
    if !tc.st.policy().modalities {
        return Ok(());
    }
    let info = tc.st.terms.dom(d).info;
    let m = tc.st.terms.arg_info(info).modality.clone();
    let name = context_name(tc, i);
    if tc.st.policy().cohesion && !common::usable_cohesion(&m.cohesion) {
        return crate::rules::type_error(tc, TypeError::VariableIsOfUnusableCohesion(name));
    }
    if tc.st.policy().polarity_modality && !common::usable_polarity(&m.polarity) {
        return crate::rules::type_error(tc, TypeError::VariableIsOfUnusablePolarity(name));
    }
    Ok(())
}

/// `nameOfBV i`, for the two error payloads above.
fn context_name(tc: &Tc<'_>, i: u32) -> Symbol {
    match tc.env.context.lookup(i) {
        Some(e) => e.name,
        None => agda_utils::intern("_"),
    }
}

/// Refuse a `Pi`/argument whose domain carries a cohesion or polarity
/// annotation.
///
/// # Why this refuses instead of dividing
///
/// Upstream's context is *divided*: `applyDomToContext` left-divides every
/// entry of `eContext` by the domain's modality, so by the time the `Var` rule
/// reads `domOfBV i` it is reading a modality that already accounts for every
/// modal position the traversal has entered.  In this port the context `Dom`s
/// are **not** divided — the divided modality lives beside them, on
/// `TCEnv::vars` (see `rules::add_context_var`) — and `TCEnv::vars` is not
/// maintained by every `addContext` in the crate, so an index into it is not
/// reliably an index into the same variable.
///
/// Using the *undivided* `Dom` in [`check_variable_usable`] is therefore a
/// **weaker** check than upstream's: a `Continuous` variable used under an
/// `@♭` argument position divides to `Sharp`, which upstream rejects and the
/// undivided reading accepts.  That is an under-rejection, which is the one
/// direction this module may not take.  So the fragment with no cohesion and
/// no polarity annotation — where division is the identity and the two
/// readings coincide — is checked exactly, and anything else is refused.
///
/// This is also where `Rules/Data.hs`'s `optExperimentalIrrelevance` and
/// `optPolarity` context rewrites would go; both are off by default upstream
/// and neither is ported, and the same guard covers them.
fn refuse_if_modal(tc: &mut Tc<'_>, d: &Dom) -> TCM<()> {
    if !tc.st.policy().modalities {
        return Ok(());
    }
    let m = tc.st.terms.arg_info(d.info).modality.clone();
    if m.cohesion != Cohesion::Continuous {
        return Err(TCErr::NotImplemented(
            "checkInternal: a cohesion-annotated domain (the context is not divided here)",
        ));
    }
    if m.polarity != common::default_polarity() {
        return Err(TCErr::NotImplemented(
            "checkInternal: a polarity-annotated domain (the context is not divided here)",
        ));
    }
    Ok(())
}

/* -------------------------------------------------------------------------- */
/* Small helpers                                                              */
/* -------------------------------------------------------------------------- */

/// `sort s`: the type `El (univSort s) (Sort s)`.
pub(crate) fn sort_as_type(tc: &mut Tc<'_>, s: SortId) -> Type {
    let up = crate::rules::term::univ_sort(tc, s);
    let term = tc.st.terms.sort_term(Tier::Scratch, s);
    Type { sort: up, term }
}

/// `absBody`: the body of an `Abs`, raised if the binder was a `NoAbs`.
fn open_abs(tc: &mut Tc<'_>, b: Abs<TermId>) -> TermId {
    match b.kind {
        AbsKind::Abs => b.body,
        AbsKind::NoAbs => {
            let rho = crate::substitute::raise_s(&mut tc.st.terms, 1);
            crate::substitute::apply_subst_term(&mut tc.st.terms, Tier::Scratch, rho, b.body)
        }
    }
}

/// `suggests [Suggestion vb, Suggestion b]`: the first name that is not `_`.
fn suggest(_tc: &Tc<'_>, from_term: Symbol, from_type: Symbol) -> Symbol {
    let underscore = agda_utils::intern("_");
    if from_term != underscore {
        from_term
    } else {
        from_type
    }
}

/// A `GenericError`, spelled once so the call sites read like upstream's
/// `typeError`.
fn generic_error<A>(tc: &mut Tc<'_>, msg: &'static str) -> TCM<A> {
    crate::rules::generic_error(tc, msg)
}

/* -------------------------------------------------------------------------- */
/* Tests                                                                      */
/* -------------------------------------------------------------------------- */

#[cfg(test)]
mod tests {
    use super::*;

    /// `Action` is `Copy` and small; the enum is the whole deviation, so pin
    /// it.  `Abstract` carries `abstr`'s state (a name, a type, a term, a
    /// count), which is what the bound allows for.
    #[test]
    fn action_is_copy_and_small() {
        let n = std::mem::size_of::<Action>();
        assert!(n <= 32, "Action is {n} bytes");
        let a = Action::Default;
        let b = a;
        assert_eq!(a, b);
        assert_ne!(Action::Default, Action::EraseUnused);
    }

    /// `modalityAction` keeps the *term*'s modality for both upstream actions.
    #[test]
    fn modality_action_keeps_the_term_modality() {
        let mut from_type = common::default_modality();
        from_type.quantity = common::Quantity::Quantity0(common::Q0Origin::Q0Inferred);
        let from_term = common::default_modality();
        for a in [Action::Default, Action::EraseUnused] {
            assert_eq!(a.modality(&from_type, &from_term), from_term);
        }
    }

    /// The memory guard never reads `/proc` below its arming size.
    #[test]
    fn the_guard_is_armed_only_past_its_size() {
        assert!(crate::mem_guard::ARM_BYTES >= 1 << 20);
    }
}
