//! `Agda.TypeChecking.Rules.LHS`: checking the left-hand side of a clause.
//!
//! # What this module is for
//!
//! Everything downstream of pattern matching waits on this file.  Coverage
//! checking consumes the [`Clause`](crate::syntax_internal::Clause)s it
//! produces; the termination checker consumes the same; and the elaborator
//! cannot even *form* a checkable unit out of a clause whose left-hand side has
//! a constructor in it until the telescope of pattern variables exists.
//!
//! # The shape of the port
//!
//! Upstream `checkLeftHandSide` is CPS over a `Problem` that carries its own
//! continuation (`_problemCont :: LHSState a -> TCM a`).  Here the continuation
//! is a *parameter* of [`check_left_hand_side`] and the state is plain data:
//! the loop in [`check_lhs`] runs to completion and then calls it.  Nothing is
//! stored, so nothing has to be defunctionalised — the same trade
//! `rules/mod.rs` makes for `TypeCheckingProblem`, for the same reason.
//!
//! The loop itself is a `loop`, not recursion.  Upstream's `checkLHS` is
//! tail-recursive and each iteration consumes one pattern, so the depth follows
//! the source text; but anything with a stack shape gets
//! an explicit one, and a `loop` costs nothing.
//!
//! # What is implemented, and what raises `NotImplemented`
//!
//! Handled: variable patterns, wildcards, constructor patterns (including
//! nested ones, via `updateProblemEqs`), literal patterns, dot patterns,
//! as-patterns, absurd patterns on visibly empty types, implicit-argument
//! insertion, **record patterns** (`splitCon … Nothing`, the constructor
//! from `getRecordConstructor`), **projection (copattern) patterns** via
//! [`split_rest`], and
//! **cubical face-constraint patterns** (`(i = i0)`) via [`partial`].
//!
//! Every other pattern form raises [`TCErr::NotImplemented`], never falls
//! through:
//!
//! | form | why |
//! |---|---|
//! | `A.DefP` | higher inductive types |
//! | `A.WithP` | see below: a with-pattern never reaches a *split* |
//! | `A.PatternSynP` | should have been expanded by the scope checker |
//! | index refinement | see [`unify`]; the unifier here does not refine |
//! | refinement *of a module parameter* by matching | upstream's `cxt`/`paramSub`; see [`check_left_hand_side`] |
//!
//! # Soundness
//!
//! Three places in a left-hand side can silently admit a wrong program, and all
//! three are closed here in the *rejecting* direction:
//!
//! * **A dot pattern** is checked, exactly as upstream: `checkExpr e a` and
//!   then `equalTerm a u v` against the term the position actually got.  If the
//!   unifier did not determine that term, the comparison fails and the clause
//!   is rejected.  We never skip the comparison.
//! * **A forced constructor** would be unsound if we invented the forcing.  We
//!   do not.  [`unify::unify_indices`] now *does* refine — its `Solution` step
//!   turns a solved index into a dot pattern — but only where upstream's
//!   `solutionStep` does, and the forcing analysis proper (upstream's
//!   `patternBindingForcedVars`, which moves a *forced* variable's binding site
//!   into the pattern) is still unported.  [`unify::has_forced_arguments`] is
//!   checked before every split so that this stays a refusal rather than a
//!   guess if forcing is ever computed.
//! * **An absurd pattern** is an assertion that a type is empty, and accepting
//!   it wrongly is a proof of `⊥`.  [`ensure_empty_type`] is upstream's
//!   `ensureEmptyType` ([`crate::empty`]): empty means every constructor was
//!   refuted by the unifier, or an eta record has an empty field; anything the
//!   unifier cannot decide is refused.
//!
//! # Interface requests
//!
//! Two things this module needed did not exist and could not be added from
//! here (`syntax_internal.rs` and `monad/base.rs` were owned elsewhere when it
//! was written).  The first has since been added; the second has not.
//!
//! * ~~`Terms::intern_pattern_info`~~ — **provided**.  `PatternInfo` had a
//!   reader (`Terms::pattern_info`) and a table but no writer, and the table
//!   was always empty, so `pattern_info` panicked on every id *including*
//!   `PatternInfoId(0)`, which this module, `compiled_clause.rs`, `coverage/`
//!   and every test already write as a de-facto default.  `Terms::new` now
//!   seeds slot 0 with `defaultPatternInfo` (`PatternInfoId::DEFAULT`) and
//!   `Terms::intern_pattern_info` is the writer.  **Still open**: this module
//!   has not been changed to *use* it, so `PatOrigin` and as-pattern names are
//!   still not recorded on the internal patterns, upstream's
//!   `transferOrigins` is still not ported, and error messages will print a
//!   split pattern as if the system had inserted it.  What is fixed is the
//!   panic, not the information.
//! * The `TypeError` constructors for pattern errors.  Of the thirteen upstream
//!   ones this file would raise, `ShouldBePi`, `WrongHidingInLHS`,
//!   `WrongNumberOfConstructorArguments`, `ConstructorPatternInWrongDatatype`,
//!   `SplitOnIrrelevant` and — as of the projection-naming pass —
//!   `CannotEliminateWithProjection`, `CannotEliminateWithPattern`,
//!   `ComatchingDisabledForRecord`, `WrongHidingInProjection` and
//!   `IllformedProjectionPatternAbstract` exist.  The rest go through
//!   `generic_error` with upstream's message text, which is what the rest of the
//!   crate does.
//!
//!   `AmbiguousProjection` is deliberately absent: see
//!   [`disambiguate_projection`] for the guard that shows this port's
//!   ambiguity arm is not upstream's raise site.

pub mod partial;
pub mod left_inverse;
pub mod unify;

use agda_syntax::abstract_syntax as a;
use agda_syntax::abstract_syntax::name::IsProjP;
use agda_syntax::common::{
    same_hiding, unnamed, visible, ArgInfo, NamedArg, NamedName,
};

use crate::monad::base::{Tc, TCErr, TypeError, TCM};
use crate::monad::context::CxEntry;
use crate::monad::state::Defn;
use crate::substitute::{apply_subst_dom, apply_subst_term, apply_subst_type, raise_s};
use crate::syntax_internal::{
    DBPatVar, DeBruijnPattern, DomId, Elim, Pattern, PatternInfoId, QNameId, Tele, Telescope, Term,
    TermId, Tier, Type,
};

use unify::{PatSubst, UnifyResult};

/* -------------------------------------------------------------------------- */
/* The problem                                                                */
/* -------------------------------------------------------------------------- */

/// `ProblemEq`: a user pattern, the term the position was elaborated to, and
/// the domain it has.
///
/// Upstream this is `A.Pattern`, `Term`, `Dom Type`.  The abstract pattern is
/// *owned* here rather than borrowed: `updateProblemEqs` rewrites the list on
/// every iteration of the split loop, which a borrow cannot express, and a
/// pattern is 16 bytes with boxed payloads.  This is the one place in the
/// elaborator that clones abstract syntax on the ordinary path; the tree is a
/// left-hand side, so it is small.
#[derive(Clone, Debug)]
pub struct ProblemEq {
    pub pat: a::Pattern,
    pub term: TermId,
    pub dom: DomId,
}

/// `AsBinding`: `x@p` binds `x` to the term `p` matched.
#[derive(Clone, Debug)]
pub struct AsBinding {
    pub name: a::name::Name,
    pub term: TermId,
    pub ty: Type,
    pub modality: agda_syntax::common::Modality,
    /// Is the binding's `Dom` an instance?  Upstream's `AsB Name Term (Dom
    /// Type)` (`Rules/LHS/Problem.hs:216`, since #7819) carries the whole
    /// domain, and `bindAsPatterns`' `addLetBinding'` makes the let an
    /// **instance** binding when its hiding is `Instance` — that is how an
    /// instance argument that unification turned into a non-variable (or
    /// bound at a non-instance slot) stays a candidate on the right-hand side
    /// (`test/Succeed/Issue7392`).
    pub instance: bool,
}

/// `DotPattern`: `.e` in a position that elaborated to `term`.
#[derive(Clone, Debug)]
pub struct DotPattern {
    pub expr: a::Expr,
    pub term: TermId,
    pub dom: DomId,
}

/// `AbsurdPattern`: `()` at a type that must be empty.
#[derive(Clone, Debug)]
pub struct AbsurdPattern {
    pub ty: Type,
    /// The de Bruijn index (in the clause telescope) of the variable the
    /// absurd pattern stands for, when it is one: used to give that pattern
    /// variable upstream's `PatOAbsurd` origin (see [`mark_absurd_origins`]).
    pub var: Option<u32>,
    /// `Absurd r a`'s `r`: the absurd pattern's range, which an `IsEmpty`
    /// constraint it posts carries (`Rules/LHS.hs:416`).
    pub range: agda_syntax::position::Range,
}

/// `LHSState`.
///
/// `_lhsIndexedSplit` and `_lhsMatchPrio` are omitted: the first feeds
/// `conSplitModalityCheck` and the second the non-compiled matcher's
/// `DontKnow`-vs-`No` arbitration — neither of which is reachable from the
/// fragment implemented here.
#[derive(Clone, Debug)]
struct LHSState {
    /// `_lhsTel`: the types of the pattern variables.
    tel: Telescope,
    /// `_lhsOutPat`: the internal patterns built so far, in `tel`.
    ip: Vec<NamedArg<DeBruijnPattern>>,
    /// `_problemEqs`.
    eqs: Vec<ProblemEq>,
    /// `_problemRestPats`: user patterns not yet typed.
    rest: Vec<NamedArg<a::Pattern>>,
    /// `_lhsTarget`'s `Type`; the modality of its `Arg` is
    /// [`Self::target_mod`].
    ///
    /// Upstream's `_lhsTarget :: Arg Type` carries an `ArgInfo` whose modality
    /// is the *last projection's* field decoration.  Its readers upstream:
    /// `splitRest`'s `m = getModality target'`, which resurrects irrelevant
    /// pattern variables (done eagerly inside [`split_rest`]); `checkLHS`'s
    /// `updateModality`, see [`Self::target_mod`]; and `Rules/Def.hs`'s
    /// `clauseType = Just $ lhsBodyType lhsResult`, which has no reader in
    /// this port (nothing reads the `ArgInfo` of a
    /// [`Clause::ty`](crate::syntax_internal::Clause::ty)).
    target: Type,
    /// The modality of `_lhsTarget :: Arg Type`: the last projection's field
    /// decoration (`Arg ai projType` in `splitRest`), the default before any
    /// projection (`defaultArg` in `initLHSState`), and carried unchanged by
    /// every other split (`applyPatSubst rho target`, `a $> b`).
    ///
    /// Read by `checkLHS`'s `updateModality` (`Rules/LHS.hs:1002`): "If the
    /// target type is irrelevant or in Prop, we need to check the lhs in irr.
    /// cxt. (see Issue 939)".  The rest of the left-hand side *and the
    /// right-hand side* run under `applyModalityToContext` of it, which is
    /// what lets `snd ex' = p` use an irrelevant `p` for an irrelevant field
    /// (`Succeed/Issue939`).  See [`check_lhs`].
    target_mod: agda_syntax::common::Modality,
    /// `_lhsPartialSplit`: the *argument positions* of the `IsOne` proofs this
    /// left-hand side has split a `Partial` at.
    ///
    /// Upstream's is an `IntSet` of the same thing, accumulated with
    /// `psplit ++! [Just o_n]`.  Non-empty means "this clause belongs to a
    /// **system**", which is what makes [`crate::rules::def`] run
    /// `check_system_coverage` — the overlap-agreement and face-coverage
    /// checks — instead of the ordinary coverage checker.  See
    /// [`partial::split_partial`]'s soundness note for why that choice is not
    /// cosmetic.
    psplit: Vec<usize>,
    /// `_lhsMatchPrio` (`Rules/LHS/Problem.hs:240`): the priority the next
    /// split stamps on its constructor or literal pattern.  "We approximate
    /// the split causality by simply increasing the prio at each call to
    /// `updateProblemRest`" (`ProblemRest.hs:170`, issue #8559).
    prio: crate::syntax_internal::MatchPrio,
}

/// `LHSResult`: what a checked left-hand side hands to the right-hand side.
#[derive(Clone, Debug)]
pub struct LHSResult {
    /// `lhsVarTele`: the telescope of pattern variables, in dependency order.
    pub tel: Telescope,
    /// `lhsPatterns`: `tel ⊢ pats`.
    pub pats: Vec<NamedArg<DeBruijnPattern>>,
    /// `lhsHasAbsurd`: the clause has an absurd pattern, so it must have no
    /// right-hand side.
    pub has_absurd: bool,
    /// `lhsBodyType`: the type of the right-hand side, under `tel`.
    pub target: Type,
    /// `lhsAsBindings`: `x@p` bindings, to be brought into scope around the
    /// right-hand side with [`bind_as_patterns`].  Upstream deliberately does
    /// *not* bind these around the continuation (Agda issue #2303).
    pub as_bindings: Vec<AsBinding>,
    /// The user's name for each telescope slot, outermost first.  The caller
    /// needs these to enter the context; [`with_lhs_context`] does it.
    pub var_names: Vec<Option<a::name::Name>>,
    /// `lhsPartialSplit`: the argument positions of the `IsOne` proofs this
    /// clause split a cubical `Partial` at.  Non-empty means the definition is
    /// a **system**; [`crate::rules::def`] is the reader, and what it does
    /// with it is run `check_system_coverage`.
    pub psplit: Vec<usize>,
    /// The binder names of `tel` before [`final_checks`] renamed them after
    /// the user's variables: upstream's `LHSResult` carries `delta`
    /// unrenamed (`Rules/LHS.hs:803`; `vars` only renames the patterns and
    /// names the context), and that is the `clauseTel` `getDefinition`
    /// shows. [`crate::rules::def::build_clause`] uses these for the stored
    /// clause; `tel` keeps the renamed ones for everything else.
    pub clause_tel_names: Vec<agda_utils::Symbol>,
}

/* -------------------------------------------------------------------------- */
/* Entry point                                                                */
/* -------------------------------------------------------------------------- */

/// `checkLeftHandSide`.
///
/// Checks `ps` against `a`, and runs `k` **in the context of the resulting
/// pattern telescope**, as upstream's continuation is run.
///
/// # Deviation from the Haskell original: the ambient context stays ambient
///
/// Upstream flattens the ambient context Γ (the module parameters) *into* the
/// problem: it prepends `size Γ` inserted wildcard patterns, extends the type
/// with `contextToTel Γ`, and runs the whole split `unsafeInTopContext`, so
/// that the resulting `lhsVarTele` is `Γ.Δ` and a *module parameter can be
/// refined by matching* — that is what `paramSub` is for.
///
/// This port instead leaves Γ ambient and produces a Δ *relative to* it.
/// Every step of the machinery here is already relative: `init_lhs_state`
/// starts from `Tele::empty()` and every `whnf`, every `is_data_type` and the
/// unifier itself are reached through `Tc::add_context_tele`, which extends
/// the ambient context rather than replacing it.  The two agree exactly:
/// concatenating `Γ ++ Δ` is the identity on de Bruijn indices, because
/// entry `j` of Δ already lives under `Γ` plus `j` binders.  `checkClause` is
/// where the concatenation happens
/// ([`crate::rules::def`]'s `build_clause`), and the continuation runs in
/// `Γ.Δ` either way.
///
/// **What is given up is completeness, not soundness.** The unifier is handed
/// `Δ₁Γ` as its variable telescope, so Γ's variables are free indices past its
/// end: rigid, never flexible. A split that upstream would resolve by
/// *instantiating a module parameter* therefore does not unify here and comes
/// back `NoUnify`/`Stuck` — a rejection, never a wrong refinement. And no
/// clause that split at all can reach the signature anyway: `Rules/Def.hs`'s
/// [`is_trivially_covering`](crate::rules::def) accepts only a single clause
/// whose patterns are all `VarP`, which is exactly the case in which the
/// unifier never ran.
///
/// # `f`: upstream's `LetOrClause`
///
/// A projection copattern builds `self = Def f (patternsToElims ip)` — the
/// partial application of the function *being defined* to the patterns so far
/// — and applies the projection's type to it.  So the left-hand-side checker
/// needs the name of the definition it is checking.  Upstream passes
/// `ClauseLHS x` (or `LetLHS`, where [`split_rest`] is `__IMPOSSIBLE__`
/// because a `let` pattern has no projections); this port has no `let`-pattern
/// caller, so the name is not optional here.  The `let`-pattern caller is
/// [`check_left_hand_side_mf`].
pub fn check_left_hand_side<R>(
    tc: &mut Tc<'_>,
    call_range: crate::monad::base::CallRange,
    f: QNameId,
    ps: &[NamedArg<a::Pattern>],
    a: Type,
    with: Option<(crate::syntax_internal::SubstId, &[a::ProblemEq])>,
    k: impl FnOnce(&mut Tc<'_>, &LHSResult) -> TCM<R>,
) -> TCM<R> {
    check_left_hand_side_mf(tc, call_range, LetOrClause::ClauseLHS(f), ps, a, with, k)
}

/// `LetOrClause` (`Rules/LHS.hs:101`): "Are we checking a let-pattern or a
/// function clause?"
#[derive(Clone, Copy, Debug)]
pub enum LetOrClause {
    /// `LetLHS`: a `let p = e` pattern, which admits only record constructors
    /// (`notRecPat`, `checkMatchingAllowed`'s `IsData` arm).
    LetLHS,
    /// `ClauseLHS x`: a clause of the definition `x`.
    ClauseLHS(QNameId),
}

/// [`check_left_hand_side`] with upstream's `LetOrClause` argument spelled
/// out.  `call_range` is `getRange call` of the call it is traced under:
/// the left-hand side's for `CheckLHS lhs`, the pattern's for a let's
/// `CheckPattern p`.
pub fn check_left_hand_side_mf<R>(
    tc: &mut Tc<'_>,
    call_range: crate::monad::base::CallRange,
    mf: LetOrClause,
    ps: &[NamedArg<a::Pattern>],
    a: Type,
    with: Option<(crate::syntax_internal::SubstId, &[a::ProblemEq])>,
    k: impl FnOnce(&mut Tc<'_>, &LHSResult) -> TCM<R>,
) -> TCM<R> {
    let (res, hl) = check_left_hand_side_mf_deferred(tc, call_range, mf, ps, a, with, k)?;
    crate::interaction::highlighting::hl_post(tc, &hl);
    Ok(res)
}

/// [`check_left_hand_side_mf`] without the call's closing `Interactive`
/// highlighting print, which the caller makes once the rest of the
/// continuation is done: a let pattern's continuation (the let body) runs
/// after this returns ([`crate::rules::term`]'s `check_let_pat_bind`), where
/// `traceCallCPS (CheckPattern p …)` prints after it.
pub fn check_left_hand_side_mf_deferred<R>(
    tc: &mut Tc<'_>,
    call_range: crate::monad::base::CallRange,
    mf: LetOrClause,
    ps: &[NamedArg<a::Pattern>],
    a: Type,
    with: Option<(crate::syntax_internal::SubstId, &[a::ProblemEq])>,
    k: impl FnOnce(&mut Tc<'_>, &LHSResult) -> TCM<R>,
) -> TCM<(R, Option<crate::interaction::highlighting::HlFrame>)> {
    // `traceCallCPS (CheckLHS lhs)` (`Rules/LHS.hs:725`), for error rendering
    // only: a clause's is printed ([`crate::error_pretty::lhs_call`]), a let
    // pattern's `CheckPattern p` is not.
    //
    // The continuation gets back the call and the range the call was entered
    // with (`traceCallCPS` restores `eCall` and `eRange` for `ret`), the
    // range as a closure frame.
    let outer = tc.closure_range();
    let outer_call = tc.env.call.clone();
    // At the `Interactive` level the call (`CheckLHS` and `CheckPattern` are
    // both highlighted) prints before the left-hand side is checked and after
    // the continuation is done; the continuation runs under the
    // `envHighlightingRange` from before the call (`traceCallCPS`).
    let hl = crate::interaction::highlighting::hl_pre(tc, || match &call_range {
        crate::monad::base::CallRange::Set(r) => r.clone(),
        _ => agda_syntax::position::Range::None,
    });
    if hl.is_some() && !matches!(call_range, crate::monad::base::CallRange::Set(_) | crate::monad::base::CallRange::Inherit) {
        crate::interaction::highlighting::refuse_interactive(tc, "a left-hand side whose range is not known");
    }
    let hl_outer = crate::interaction::highlighting::hl_outer_range(&hl);
    let hl2 = hl.clone();
    let body = move |tc: &mut Tc<'_>| {
        crate::interaction::highlighting::hl_with_range(tc, &hl2, |tc| {
            check_left_hand_side_mf_(tc, mf, ps, a, with, move |tc, r| {
                tc.scoped(
                    |e| {
                        e.call = outer_call;
                        if let Some(o) = hl_outer {
                            std::rc::Rc::make_mut(&mut e.cold).highlighting_range = o;
                        }
                    },
                    |tc| tc.trace_range(crate::monad::base::CallRange::Base(outer), |tc| k(tc, r)),
                )
            })
        })
    };
    let res = match mf {
        LetOrClause::ClauseLHS(_) => crate::error_pretty::lhs_call(tc, call_range, body),
        LetOrClause::LetLHS => crate::error_pretty::opaque_call_ranged(tc, "CheckPattern", call_range, body),
    };
    res.map(|r| (r, hl))
}

fn check_left_hand_side_mf_<R>(
    tc: &mut Tc<'_>,
    mf: LetOrClause,
    ps: &[NamedArg<a::Pattern>],
    a: Type,
    with: Option<(crate::syntax_internal::SubstId, &[a::ProblemEq])>,
    k: impl FnOnce(&mut Tc<'_>, &LHSResult) -> TCM<R>,
) -> TCM<R> {
    let mut st = init_lhs_state(tc, ps.to_vec(), a)?;
    if let Some((with_sub, stripped)) = with {
        let eqs = with_stripped_eqs(tc, with_sub, stripped, &st)?;
        st.eqs.extend(eqs);
    }
    // `checkLHS`'s `updateModality` layers (`Rules/LHS.hs:1002`): the
    // continuation -- the final checks and the right-hand side -- runs under
    // every one of them, see [`check_lhs`].
    let mut mods: Vec<agda_syntax::common::Modality> = Vec::new();
    let st = check_lhs(tc, mf, st, &mut mods)?;
    // `transferOrigins ps qs` runs only for `Cmd_make_case`'s re-check here
    // (see [`transfer_origins`]).
    let orig = tc.env.flags.make_case().then(|| (ps.to_vec(), pi_names(tc, a)));
    // The top-level argument origins of `transferOrigins` run on every
    // left-hand side that is not a with-function's (whose `cps` this port
    // does not pass): see [`mark_inserted_arg_origins`].
    let user_ps = if with.is_none() {
        // The internal patterns' names (`Named (Just (WithOrigin Inserted
        // x))`), which `matchingArgs` reads for a named user pattern.
        let names = if ps.iter().any(|p| p.thing.name.is_some()) { pi_names(tc, a) } else { Vec::new() };
        Some((ps, names))
    } else {
        None
    };
    crate::rules::modality::apply_modalities_to_context(tc, &mods, |tc| {
        final_checks(tc, mf, st, user_ps, orig, k)
    })
}

/// The binder names of a type's leading `Pi`s (`telView`, syntactic), which
/// upstream's internal patterns carry as their argument names
/// (`teleNamedArgs`).
fn pi_names(tc: &mut Tc<'_>, a: Type) -> Vec<agda_utils::Symbol> {
    let (tel, _) = crate::telescope::tele_view(&mut tc.st.terms, a);
    tel.entries.iter().map(|e| e.name).collect()
}

/// Name the internal patterns after the telescope they instantiate
/// (`Named (Just (WithOrigin Inserted x))`), where they carry no name yet.
fn fill_pattern_names(qs: &mut [NamedArg<DeBruijnPattern>], names: &[agda_utils::Symbol]) {
    use agda_syntax::common::{Origin, Ranged, WithOrigin};
    for (q, n) in qs.iter_mut().zip(names.iter()) {
        if q.thing.name.is_none() {
            q.thing.name = Some(WithOrigin::new(
                Origin::Inserted,
                Ranged::new(agda_syntax::position::Range::None, *n),
            ));
        }
    }
}

/// The depth past which [`transfer_origins`] refuses: a pattern nested that
/// deep is user-sized data, and the walk is recursive.
const TRANSFER_DEPTH: u32 = 256;

/// `transferOrigins ps qs` (`Rules/LHS.hs:431`): copy the origins of the
/// user's patterns onto the internal ones, marking the arguments the checker
/// inserted `Inserted`.
///
/// # Deviation from the Haskell original
///
/// Upstream runs it on every left-hand side.  Here it runs only under
/// `eMakeCase` (the re-check `Cmd_make_case` does), because the origins have
/// a reader that changes a verdict — `TypeChecking/With.hs`'s `strip` keeps a
/// dotted `PatOVar` variable — and the with-function path is tuned to the
/// origins being absent.  `Cmd_make_case` needs them only to print.
pub(crate) fn transfer_origins_for_display(
    tc: &mut Tc<'_>,
    ps: &[NamedArg<a::Pattern>],
    mut qs: Vec<NamedArg<DeBruijnPattern>>,
    a: Type,
) -> TCM<Vec<NamedArg<DeBruijnPattern>>> {
    // A copy for printing (`withDisplayForm`); the checked patterns keep
    // their origins, so nothing a verdict reads changes.  Named as
    // `final_checks` names them under `Cmd_make_case`, which
    // `matchingArgs` needs for a named pattern.
    let names = pi_names(tc, a);
    fill_pattern_names(&mut qs, &names);
    transfer_origins(tc, ps, qs, 0)
}

/// Name a constructor pattern's arguments after the constructor's own
/// telescope, past the parameters (`transferOrigins`' `matchingArgs` reads a
/// hidden argument's name).
fn fill_con_pattern_names(
    tc: &mut Tc<'_>,
    c: crate::syntax_internal::ConHeadId,
    qs: &mut [NamedArg<DeBruijnPattern>],
) {
    let cname = tc.st.terms.con_head(c).name;
    if let Some(def) = tc.st.def_id(cname).and_then(|d| tc.st.definition(d)).cloned() {
        if let Defn::Constructor(cd) = &def.the_def {
            let ty = def.ty.get();
            let (tel, _) = crate::telescope::tele_view(&mut tc.st.terms, ty);
            let names: Vec<agda_utils::Symbol> =
                tel.entries.iter().skip(cd.n_pars as usize).map(|e| e.name).collect();
            fill_pattern_names(qs, &names);
        }
    }
}

fn transfer_origins(
    tc: &mut Tc<'_>,
    ps: &[NamedArg<a::Pattern>],
    qs: Vec<NamedArg<DeBruijnPattern>>,
    depth: u32,
) -> TCM<Vec<NamedArg<DeBruijnPattern>>> {
    use agda_syntax::common::{not_visible, Origin};
    if depth > TRANSFER_DEPTH {
        return Err(TCErr::NotImplemented("transferOrigins on a pattern nested too deeply"));
    }
    let mut out = Vec::with_capacity(qs.len());
    let mut pi = 0usize;
    for mut q in qs {
        let Some(p) = ps.get(pi) else {
            // `transfers [] qs | all notVisible qs = map (setOrigin Inserted) qs`.
            if !not_visible(&q.info.hiding) {
                return Err(TCErr::NotImplemented(
                    "transferOrigins: an internal pattern with no user pattern",
                ));
            }
            q.info.origin = Origin::Inserted;
            out.push(q);
            continue;
        };
        if matching_args(p, &q) {
            // `mapNameOf (maybe id (const . Just) $ getNameOf p)`.
            if let Some(n) = &p.thing.name {
                q.thing.name = Some(n.clone());
            }
            q.info.origin = p.info.origin;
            q.thing.thing = transfer(tc, &p.thing.thing, q.thing.thing, depth)?;
            out.push(q);
            pi += 1;
        } else {
            q.info.origin = Origin::Inserted;
            out.push(q);
        }
    }
    if pi < ps.len() {
        return Err(TCErr::NotImplemented(
            "transferOrigins: a user pattern with no internal pattern",
        ));
    }
    return Ok(out);

    fn matching_args(p: &NamedArg<a::Pattern>, q: &NamedArg<DeBruijnPattern>) -> bool {
        if p.thing.thing.is_proj_p().is_some() {
            return matches!(q.thing.thing, Pattern::ProjP(..));
        }
        if visible(&p.info.hiding) && visible(&q.info.hiding) {
            return true;
        }
        if same_hiding(&p.info.hiding, &q.info.hiding) {
            match (&p.thing.name, &q.thing.name) {
                (None, _) => return true,
                (Some(x), Some(y)) => return x.thing.thing == y.thing.thing,
                (Some(_), None) => return false,
            }
        }
        false
    }

    fn transfer(
        tc: &mut Tc<'_>,
        p: &a::Pattern,
        q: DeBruijnPattern,
        depth: u32,
    ) -> TCM<DeBruijnPattern> {
        use crate::syntax_internal::{PatOrigin, PatternInfo};
        // `asView p`.
        let mut as_b: Vec<agda_utils::Symbol> = Vec::new();
        let mut p = p;
        while let a::Pattern::AsP(ap) = p {
            as_b.push(agda_utils::intern(&ap.name.un_bind().concrete.to_string()));
            p = &ap.pattern;
        }
        let pat_orig = |p: &a::Pattern| -> TCM<PatOrigin> {
            Ok(match p {
                a::Pattern::VarP(x) => {
                    PatOrigin::PatOVar(agda_utils::intern(&x.un_bind().concrete.to_string()))
                }
                a::Pattern::DotP(_) => PatOrigin::PatODot,
                a::Pattern::ConP(_) => PatOrigin::PatOCon,
                a::Pattern::RecP(_) => PatOrigin::PatORec,
                a::Pattern::WildP(_) => PatOrigin::PatOWild,
                a::Pattern::AbsurdP(_) => PatOrigin::PatOAbsurd,
                a::Pattern::LitP(_) => PatOrigin::PatOLit,
                a::Pattern::EqualP(_) => PatOrigin::PatOCon,
                _ => return Err(TCErr::NotImplemented("transferOrigins: patOrig __IMPOSSIBLE__")),
            })
        };
        Ok(match (p, q) {
            (a::Pattern::ConP(cp), Pattern::ConP(c, mut cpi, qs)) => {
                cpi.info = tc.st.terms.intern_pattern_info(PatternInfo {
                    origin: PatOrigin::PatOCon,
                    as_names: as_b,
                });
                // The arguments are named after the constructor's own
                // telescope, past the parameters.
                let mut qs = qs.into_vec();
                fill_con_pattern_names(tc, c, &mut qs);
                let qs = transfer_origins(tc, &cp.args, qs, depth + 1)?;
                Pattern::ConP(c, cpi, qs.into_boxed_slice())
            }
            // ```haskell
            // ((asB , A.RecP _kwr pi fs) , ConP c (ConPatternInfo i r ft mb l prio) qs) -> do
            //   let Def d _  = unEl $ unArg $ fromMaybe __IMPOSSIBLE__ mb
            //       axs = map' (nameConcrete . qnameName . unArg) (conFields c) `withArgsFrom` qs
            //       cpi = ConPatternInfo (PatternInfo PatORec asB) r ft mb l prio
            //   ps <- insertMissingFieldsFail ConORec d (const $ A.WildP empty) fs axs
            //   ConP c cpi <$> transfers ps qs
            // ```
            (a::Pattern::RecP(rp), Pattern::ConP(c, mut cpi, qs)) => {
                let d = match &cpi.ty {
                    Some(t) => match tc.st.terms.view(t.thing.term) {
                        Term::Def(d, _) => d,
                        _ => return crate::monad::base::impossible(),
                    },
                    None => return crate::monad::base::impossible(),
                };
                let fields = tc.st.terms.con_head(c).fields.clone();
                // `withArgsFrom`: zips, so the shorter list wins; the two
                // have the record's field count.
                let axs: Vec<(agda_syntax::common::ArgInfo, agda_syntax::concrete::Name)> = fields
                    .iter()
                    .zip(qs.iter())
                    .map(|(f, q)| (q.info.clone(), tc.st.terms.qname(f.thing).name.concrete.clone()))
                    .collect();
                cpi.info = tc.st.terms.intern_pattern_info(PatternInfo {
                    origin: PatOrigin::PatORec,
                    as_names: as_b,
                });
                let ps = insert_missing_fields_pat_axs(tc, d, &rp.fields, &axs)?;
                // Named after the constructor's telescope, as for a
                // constructor pattern above: `matchingArgs` compares a hidden
                // field's name.
                let mut qs = qs.into_vec();
                fill_con_pattern_names(tc, c, &mut qs);
                let qs = transfer_origins(tc, &ps, qs, depth + 1)?;
                Pattern::ConP(c, cpi, qs.into_boxed_slice())
            }
            (p, Pattern::ConP(c, mut cpi, qs)) => {
                cpi.info = tc.st.terms.intern_pattern_info(PatternInfo {
                    origin: pat_orig(p)?,
                    as_names: as_b,
                });
                Pattern::ConP(c, cpi, qs)
            }
            (p, Pattern::VarP(_, x)) => {
                let i = tc.st.terms.intern_pattern_info(PatternInfo {
                    origin: pat_orig(p)?,
                    as_names: as_b,
                });
                Pattern::VarP(i, x)
            }
            (p, Pattern::DotP(_, u)) => {
                let i = tc.st.terms.intern_pattern_info(PatternInfo {
                    origin: pat_orig(p)?,
                    as_names: as_b,
                });
                Pattern::DotP(i, u)
            }
            (p, Pattern::LitP(_, l)) => {
                let i = tc.st.terms.intern_pattern_info(PatternInfo {
                    origin: pat_orig(p)?,
                    as_names: as_b,
                });
                Pattern::LitP(i, l)
            }
            (_, q) => q,
        })
    }
}

/// The with-function half of `checkLeftHandSide` (`Rules/LHS.hs:845–856`):
///
/// ```haskell
/// withEqs <- updateProblemEqs $ applySubst withSub strippedPats
/// -- Jesper, 2017-05-13: re-check the stripped patterns here!
/// inTopContext $ addContext (st0 ^. lhsTel) $
///   forM_ withEqs recheckStrippedWithPattern
/// let st = over (lhsProblem . problemEqs) (++! withEqs) st0
/// ```
///
/// `inTopContext` is not spelled here because it is already the situation: a
/// with-function is checked by [`crate::rules::def`]'s `check_with_function`
/// inside `Tc::in_top_context` with an empty parameter telescope, and this
/// port keeps Γ ambient rather than flattening it into the problem (see the
/// deviation note on [`check_left_hand_side`]).  So `addContext (st0 ^.
/// lhsTel)` *is* `add_context_tele(&st.tel)`.
fn with_stripped_eqs(
    tc: &mut Tc<'_>,
    with_sub: crate::syntax_internal::SubstId,
    stripped: &[a::ProblemEq],
    st: &LHSState,
) -> TCM<Vec<ProblemEq>> {
    if stripped.is_empty() {
        return Ok(Vec::new());
    }
    // `applySubst withSub strippedPats`, and across the two `ProblemEq` types:
    // `agda-syntax` carries the handles opaquely, `agda-tc` resolves them.
    let mut eqs: Vec<ProblemEq> = Vec::with_capacity(stripped.len());
    for e in stripped {
        let v = TermId::from_abstract(e.inst);
        let d = crate::syntax_internal::DomId::from_abstract(e.ty);
        let v = apply_subst_term(&mut tc.st.terms, Tier::Scratch, with_sub, v);
        let d = apply_subst_dom(&mut tc.st.terms, Tier::Scratch, with_sub, d);
        eqs.push(ProblemEq {
            pat: e.in_pat.clone(),
            term: v,
            dom: d,
        });
    }
    let tel = st.tel.clone();
    tc.add_context_tele(&tel, |tc| {
        let eqs = update_problem_eqs(tc, eqs)?;
        for e in &eqs {
            recheck_stripped_with_pattern(tc, e)?;
        }
        Ok(eqs)
    })
}

/// `recheckStrippedWithPattern` (`Rules/LHS.hs:597`):
///
/// ```haskell
/// recheckStrippedWithPattern (ProblemEq p v a)
///   | A.WildP{} <- p = return ()
///   | otherwise      = checkInternal v CmpLeq (unDom a)
///       `catchError` \_ -> typeError $ IllTypedPatternAfterWithAbstraction p
/// ```
///
/// # Why this exists at all
///
/// With-abstraction can change the type of a variable, so a pattern that was
/// well typed in the parent clause need not be well typed in the with-clause.
/// Agda issue #2998 is the specification: a with-clause is allowed to replace
/// the parent's constructor pattern by a *variable* only because the
/// instantiation is re-checked here.  Accepting a stripped pattern without
/// re-checking it — which is what this port did until
/// [`crate::check_internal`] existed — is "in general not type-safe since the
/// types of some variables in the constructor pattern may have changed".
///
/// # Deviation: only a *type* error is renamed
///
/// Upstream's `catchError` swallows whatever went wrong and reports
/// `IllTypedPatternAfterWithAbstraction`.  Here only a [`TCErr::TypeError`] is
/// relabelled that way.  A [`TCErr::NotImplemented`] is a statement about this
/// port, not about the user's program, and relabelling it would be a confident
/// wrong answer — the thing `agda-cli`'s vetted-name table exists to prevent;
/// a [`TCErr::PatternErr`] means "blocked", which is not the same claim as
/// "ill-typed" and which the constraint machinery above still knows what to do
/// with.  Both keep propagating, and both still reject the clause, so the
/// difference is the tag and never the verdict.
fn recheck_stripped_with_pattern(tc: &mut Tc<'_>, e: &ProblemEq) -> TCM<()> {
    if matches!(e.pat, a::Pattern::WildP(_)) {
        return Ok(());
    }
    let ty = tc.st.terms.dom(e.dom).as_type();
    match crate::check_internal::check_internal(
        tc,
        e.term,
        crate::monad::base::Comparison::CmpLeq,
        ty,
    ) {
        Ok(()) => Ok(()),
        Err(TCErr::TypeError(_)) => crate::rules::type_error(
            tc,
            crate::monad::base::TypeError::IllTypedPatternAfterWithAbstraction,
        ),
        Err(e) => Err(e),
    }
}

/// `initLHSState`, with an empty parameter telescope.
fn init_lhs_state(
    tc: &mut Tc<'_>,
    ps: Vec<NamedArg<a::Pattern>>,
    a: Type,
) -> TCM<LHSState> {
    update_problem_rest(
        tc,
        LHSState {
            tel: Tele::empty(),
            ip: Vec::new(),
            eqs: Vec::new(),
            rest: ps,
            target: a,
            // `Arg (defaultArgInfo { argInfoModality = unitModality }) a`
            // (`Rules/LHS/ProblemRest.hs:111`).
            target_mod: agda_syntax::common::unit_modality(),
            psplit: Vec::new(),
            // `empty`, and `updateProblemRest` makes it 1.
            prio: 0,
        },
    )
}

/* -------------------------------------------------------------------------- */
/* Moving patterns into the problem                                           */
/* -------------------------------------------------------------------------- */

/// `telViewUpTo'`, but reducing, and reducing *in the telescope built so far*.
///
/// [`crate::telescope::tele_view_up_to`] peels syntactic `Pi`s only; on a
/// left-hand side the target routinely has to be unfolded to expose the next
/// one (`f : Fun A B` with `Fun X Y = X -> Y`).  Iterative, so the depth of the
/// *normal form* does not touch the Rust stack.
fn pi_view(tc: &mut Tc<'_>, n_max: usize, t0: Type) -> TCM<(Telescope, Type)> {
    let mut tel = Tele::empty();
    let mut t = t0;
    while tel.len() < n_max {
        let so_far = tel.clone();
        let b = tc.add_context_tele(&so_far, |tc| crate::reduce::whnf(tc, t.term))?;
        let head = b.ignore();
        t = Type {
            sort: t.sort,
            term: head,
        };
        let Term::Pi(dom, cod) = tc.st.terms.view(head) else {
            break;
        };
        tel.extend(cod.name, dom);
        t = if cod.is_no_abs() {
            let rho = raise_s(&mut tc.st.terms, 1);
            apply_subst_type(&mut tc.st.terms, Tier::Scratch, rho, cod.body)
        } else {
            cod.body
        };
    }
    Ok((tel, t))
}

/// `telViewUpToPathBoundary' n t` (`Telescope.hs:545`): peel up to `n` `Pi`s
/// *or path types*, a path `PathP A x y` being read as `(i : I) → A i` with
/// the boundary `(i, (x, y))`.
///
/// ```haskell
/// telViewUpToPathBoundary' n t = if n == 0 then done t else do
///   pathViewAsPi' t >>= \case
///     Left ((a, b), xy)     -> addEndPoints xy <$> recurse a b
///     Right (El _ (Pi a b)) -> recurse a b
///     Right t               -> done t
///   where
///     addEndPoints xy (telv@(TelV tel _), Boundary cs) =
///       let !s = size tel - 1
///       in (telv, Boundary $ (s, raise (size tel) xy) : cs)
/// ```
///
/// The boundary is returned as `(i, x, y)` with `i` the de Bruijn index of the
/// interval variable in the returned telescope and `x`, `y` in the context
/// extended by the whole telescope -- upstream's `Boundary`.
pub(crate) fn tel_view_up_to_path_boundary(
    tc: &mut Tc<'_>,
    n_max: usize,
    t0: Type,
) -> TCM<(Telescope, Type, Vec<(u32, TermId, TermId)>)> {
    let mut tel = Tele::empty();
    let mut t = t0;
    // `(binder position, x, y)` with `x`, `y` in the context *before* that
    // binder; raised at the end, once the telescope's size is known.
    let mut raw: Vec<(usize, TermId, TermId)> = Vec::new();
    while tel.len() < n_max {
        let so_far = tel.clone();
        let b = tc.add_context_tele(&so_far, |tc| crate::reduce::whnf(tc, t.term))?;
        let head = b.ignore();
        t = Type {
            sort: t.sort,
            term: head,
        };
        if let Term::Pi(dom, cod) = tc.st.terms.view(head) {
            tel.extend(cod.name, dom);
            t = if cod.is_no_abs() {
                let rho = raise_s(&mut tc.st.terms, 1);
                apply_subst_type(&mut tc.st.terms, Tier::Scratch, rho, cod.body)
            } else {
                cod.body
            };
            continue;
        }
        // `pathViewAsPi'whnf` (`Telescope/Path.hs`): the binder is named
        // after the line's own lambda, or `"i"`, and its domain is
        // `defaultDom I`; the codomain is `El (raise 1 s) (raise 1 A @ var 0)`.
        let crate::monad::builtin::PathView::PathType {
            sort,
            ty: (_, line),
            lhs: (_, x),
            rhs: (_, y),
            ..
        } = crate::monad::builtin::path_view(tc, t)
        else {
            break;
        };
        let name = match tc.st.terms.view(line) {
            Term::Lam(_, b) => b.name,
            _ => agda_utils::intern("i"),
        };
        let interval = crate::primitive::cubical::base::prim_interval_type(tc)?;
        let idom = crate::rules::term::mk_dom(tc, &common_default_arg_info(), interval);
        raw.push((tel.len(), x, y));
        tel.extend(name, idom);
        let rho = raise_s(&mut tc.st.terms, 1);
        let line1 = apply_subst_term(&mut tc.st.terms, Tier::Scratch, rho, line);
        let sort1 = crate::substitute::apply_subst_sort(&mut tc.st.terms, Tier::Scratch, rho, sort);
        let info = tc.st.terms.intern_arg_info(common_default_arg_info());
        let v0 = tc.st.terms.var(Tier::Scratch, 0, &[]);
        let body = crate::substitute::apply_elims(
            &mut tc.st.terms,
            Tier::Scratch,
            line1,
            &[Elim::Apply(info, v0)],
        );
        t = Type {
            sort: sort1,
            term: body,
        };
    }
    let n = tel.len();
    let mut boundary = Vec::with_capacity(raw.len());
    for (j, x, y) in raw {
        let k = (n - j) as u32;
        let rho = raise_s(&mut tc.st.terms, k);
        let x = apply_subst_term(&mut tc.st.terms, Tier::Scratch, rho, x);
        let y = apply_subst_term(&mut tc.st.terms, Tier::Scratch, rho, y);
        boundary.push(((n - j - 1) as u32, x, y));
    }
    Ok((tel, t, boundary))
}

fn common_default_arg_info() -> ArgInfo {
    agda_syntax::common::default_arg_info()
}

/// `implicitP`: the wildcard pattern the checker inserts for a hidden domain.
fn implicit_p(info: &ArgInfo) -> NamedArg<a::Pattern> {
    let mut info = info.clone();
    info.origin = agda_syntax::common::Origin::Inserted;
    agda_syntax::common::Arg::new(
        info,
        unnamed(a::Pattern::WildP(Box::new(
            agda_syntax::info::pat_no_range(),
        ))),
    )
}

/// The bare `ArgName` of a `NamedName`.
fn bare(n: &NamedName) -> agda_utils::Symbol {
    n.thing.thing
}

/// Does this user pattern fill this domain?  Upstream's `insertImplicit`, cut
/// down to the two questions that matter: same hiding, and — if the pattern is
/// named — the same name.
///
/// # Deviation from the Haskell original: which name
///
/// Upstream compares against `bareNameWithDefault "_" dom`, i.e. the `Dom`'s
/// `domName`.  This port stores that name only when the user *wrote* one
/// ([`crate::rules::term::mk_dom_named`]), rather than running upstream's
/// `forceName` at construction; the caller therefore passes
/// [`crate::rules::application::dom_label`], which is `domName` if there is
/// one and the `Pi`'s **binder** name otherwise — the string `forceName` would
/// have defaulted to.
///
/// Comparing against `Dom::name` *alone* was tried and is wrong, for the
/// reason it was wrong before `mk_dom_named` existed: a `Dom` built anywhere
/// but a typed binding still has no name, so the test could never succeed and
/// a named implicit pattern always looked to `insertImplicitPatternsT` like a
/// name the telescope does not have — upstream's `NoSuchName x`, which is
/// `typeError WrongHidingInLHS` (`Rules/LHS/Implicit.hs:103`).  Measured:
/// `Type-of {A = A} _ = A` (the first declaration of `test/Fail/Issue2324`,
/// and legal Agda) came out `[WrongHidingInLHS]`, and so did
/// `test/Fail/OpaqueUnfoldType` and `test/Succeed/Issue1436-15` and
/// `test/Succeed/OpaqueUnfoldLiftType`.  The fallback keeps all four.
fn fits(p: &NamedArg<a::Pattern>, binder: agda_utils::Symbol, info: &ArgInfo) -> bool {
    if !same_hiding(p, info) {
        return false;
    }
    match p.thing.name.as_ref() {
        None => true,
        Some(n) => bare(n) == binder,
    }
}

/// `insertImplicitSizeLtPatterns t` (`Rules/LHS/Implicit.hs:42`): implicit
/// patterns for the hidden prefix of `t`, up to and including its last
/// `SIZELT` domain.  "In case of blocked type, we return no."
fn insert_implicit_size_lt_patterns(tc: &mut Tc<'_>, t: Type) -> TCM<Vec<NamedArg<a::Pattern>>> {
    let Some(test) = crate::sized_types::is_size_type_test(tc) else {
        return Ok(Vec::new());
    };
    let (tel, _) = crate::telescope::tele_view_up_to_m(tc, usize::MAX, t)?;
    let mut ts: Vec<(ArgInfo, bool)> = Vec::new();
    for e in &tel.entries {
        let d = tc.st.terms.dom(e.dom);
        let info: ArgInfo = tc.st.terms.arg_info(d.info).clone();
        if visible(&info) {
            break;
        }
        let ty = d.value;
        let r = crate::reduce::reduce(tc, ty)?;
        let is_lt = matches!(
            test.test(&mut tc.st.terms, r),
            Some(crate::sized_types::BoundedSize::BoundedLt(_))
        );
        ts.push((info, is_lt));
    }
    // `dropWhileEndM (not <.> isSizeLt . snd . unDom) ts`.
    while ts.last().is_some_and(|(_, lt)| !lt) {
        ts.pop();
    }
    Ok(ts.iter().map(|(info, _)| implicit_p(info)).collect())
}

/// `insertImplicitPatternsT`.
pub(crate) fn insert_implicit_patterns_t(
    tc: &mut Tc<'_>,
    exh: crate::rules::ExpandHidden,
    ps: Vec<NamedArg<a::Pattern>>,
    a: Type,
) -> TCM<Vec<NamedArg<a::Pattern>>> {
    let mut out: Vec<NamedArg<a::Pattern>> = Vec::with_capacity(ps.len());
    let mut it = ps.into_iter().peekable();
    let mut consumed = Tele::empty();
    let mut t = a;
    // Upstream's `insImp p tel` (`Rules/LHS/Implicit.hs:100-104`) looks for a
    // hidden pattern `p` in the whole hidden prefix `tel` *before* inserting
    // anything, and if it is not there (`NoSuchName`, `BadImplicits`) raises
    // `WrongHidingInLHS`.  This loop inserts one domain at a time instead, so
    // `pending` records "implicits are being inserted on behalf of the hidden
    // pattern in front of us".  When the hidden prefix runs out while
    // `pending` is set, that is upstream's failed search: the same error,
    // raised a few insertions later, with nothing observable in between.
    // (`test/Fail/Issue4482`: `{B = B} {A = A}` against `{A} {B} {C}`.)
    let mut pending = false;
    loop {
        let so_far = consumed.clone();
        let b = tc.add_context_tele(&so_far, |tc| crate::reduce::whnf(tc, t.term))?;
        let head = b.ignore();
        let Term::Pi(dom, cod) = tc.st.terms.view(head) else {
            // `reduce a >>= piOrPath >>= \case Left (dom, cod) -> …`
            // (`Implicit.hs:91`): insertion continues *through* a path type,
            // whose interval argument is a visible domain.  Without this,
            // `f i x = b` at `(λ {a : A} (x : B) → b) ≡ …` never inserts the
            // `{a}` after `i` (`test/Succeed/Issue2722`).
            let ht = Type {
                sort: t.sort,
                term: head,
            };
            let crate::monad::builtin::PathView::PathType {
                sort, ty: (_, line), ..
            } = crate::monad::builtin::path_view(tc, ht)
            else {
                if pending {
                    // `setCurrentRange p` (`Implicit.hs:82`).
                    return at_pattern(tc, it.peek(), wrong_hiding_in_lhs);
                }
                break;
            };
            match it.peek() {
                None => break,
                Some(p) if visible(p) => out.push(it.next().expect("peeked")),
                Some(p) => return at_pattern(tc, Some(p), wrong_hiding_in_lhs),
            }
            let name = match tc.st.terms.view(line) {
                Term::Lam(_, lb) => lb.name,
                _ => agda_utils::intern("i"),
            };
            let interval = crate::primitive::cubical::base::prim_interval_type(tc)?;
            let idom = crate::rules::term::mk_dom(tc, &common_default_arg_info(), interval);
            consumed.extend(name, idom);
            let rho = raise_s(&mut tc.st.terms, 1);
            let line1 = apply_subst_term(&mut tc.st.terms, Tier::Scratch, rho, line);
            let sort1 = crate::substitute::apply_subst_sort(&mut tc.st.terms, Tier::Scratch, rho, sort);
            let ai = tc.st.terms.intern_arg_info(common_default_arg_info());
            let v0 = tc.st.terms.var(Tier::Scratch, 0, &[]);
            let body = crate::substitute::apply_elims(
                &mut tc.st.terms,
                Tier::Scratch,
                line1,
                &[Elim::Apply(ai, v0)],
            );
            t = Type {
                sort: sort1,
                term: body,
            };
            continue;
        };
        let info: ArgInfo = tc.st.terms.arg_info(tc.st.terms.dom(dom).info).clone();
        if visible(&info) {
            match it.peek() {
                None => break,
                Some(p) if visible(p) => out.push(it.next().expect("peeked")),
                // A hidden pattern against a visible domain: upstream's
                // `BadImplicits`.
                Some(p) => return at_pattern(tc, Some(p), wrong_hiding_in_lhs),
            }
        } else {
            // `bareNameWithDefault "_" dom`, not the binder name: they differ
            // for `{_ = A : Set} → …`, where `f {A = p}` is upstream's
            // `NoSuchName` and hence `[WrongHidingInLHS]`.
            let label = crate::rules::application::dom_label(tc, dom, cod.name);
            let take = it.peek().is_some_and(|p| fits(p, label, &info));
            if take {
                out.push(it.next().expect("peeked"));
                pending = false;
            } else {
                if it.peek().is_none() && exh.is_dont_expand_last() {
                    // `insertImplicitPatternsT DontExpandLast [] a =
                    // insertImplicitSizeLtPatterns a`: "Even if
                    // 'DontExpandLast', trailing SIZELT patterns are inserted"
                    // (`Rules/LHS/Implicit.hs:45-60`).
                    if crate::sized_types::sized_types_option(tc) {
                        let rest = tc.add_context_tele(&so_far, |tc| {
                            insert_implicit_size_lt_patterns(tc, t)
                        })?;
                        out.extend(rest);
                    }
                    break;
                }
                // "If p is a projection pattern, make it visible for the
                // purpose of calling insImp" (`Implicit.hs:84-86`): a
                // projection is never searched for, whatever hiding its
                // record argument was written with (`{{stateMonad}}` in
                // `test/Succeed/Copatterns`).
                pending = it.peek().is_some_and(|p| {
                    !visible(p) && !matches!(&p.thing.thing, a::Pattern::ProjP(_))
                });
                out.push(implicit_p(&info));
            }
        }
        consumed.extend(cod.name, dom);
        t = if cod.is_no_abs() {
            let rho = raise_s(&mut tc.st.terms, 1);
            apply_subst_type(&mut tc.st.terms, Tier::Scratch, rho, cod.body)
        } else {
            cod.body
        };
    }
    out.extend(it);
    Ok(out)
}

/// `suspendErrors`/`softTypeError`: run a speculative branch and give the error
/// *back*, rather than swallowing it.
///
/// [`crate::monad::base::try_speculative`] returns `Option`, which is right for
/// its callers and wrong here: `checkLHS` tries each equation in turn and
/// reports the **first** failure if none works, so the error has to survive the
/// rollback.  The `PatternErr` asymmetry is preserved exactly as it is there —
/// see that function's doc comment for why it must not roll back.
pub(crate) fn try_soft<T>(
    tc: &mut Tc<'_>,
    f: impl FnOnce(&mut Tc<'_>) -> TCM<T>,
) -> TCM<T> {
    let mark = tc.st.undo_mark();
    match f(tc) {
        Ok(v) => {
            tc.st.commit(mark);
            Ok(v)
        }
        Err(e @ TCErr::PatternErr(_)) => {
            tc.st.commit(mark);
            Err(e)
        }
        Err(e) => {
            tc.st.rollback(mark);
            Err(e)
        }
    }
}

/// `typeError WrongHidingInLHS`.
///
/// Upstream has three call sites and this port has one for each of them:
/// `Rules/LHS/Implicit.hs:102` (`insertImplicitPatterns` gets `BadImplicits`),
/// `Rules/LHS/ProblemRest.hs:126`, and `Rules/LHS.hs:244`.  It was a
/// `GenericError` carrying upstream's own wording, which `agda-cli` refuses to
/// tag, so all three rejected for the golden's reason and exited 86.  The
/// three `test/Fail` goldens are `WrongHidingInLHS`, `Issue2075` and
/// `Issue3074`.
fn wrong_hiding_in_lhs<T>(tc: &mut Tc<'_>) -> TCM<T> {
    crate::rules::type_error(tc, TypeError::WrongHidingInLHS)
}

/// `setCurrentRange p`, for an error about the pattern `p` (`getRange` of a
/// `NamedArg` is its pattern's), or the current range when there is none.
fn at_pattern<T>(
    tc: &mut Tc<'_>,
    p: Option<&NamedArg<a::Pattern>>,
    k: impl FnOnce(&mut Tc<'_>) -> TCM<T>,
) -> TCM<T> {
    match p {
        Some(p) => {
            let r = crate::monad::base::CallRange::of(agda_syntax::position::HasRange::range(&p.thing.thing));
            tc.trace_range(r, k)
        }
        None => k(tc),
    }
}

/// `useNamesFromPattern`: rename the telescope's binders after the patterns.
///
/// Cosmetic — it decides what the goal display calls the variable — but it is
/// also what `getUserVariableNames` has to agree with, so it is not optional.
fn use_names_from_pattern(
    tc: &mut Tc<'_>,
    ps: &[NamedArg<a::Pattern>],
    tel: &Telescope,
) -> Telescope {
    let mut out = tel.clone();
    for (e, p) in out.entries.iter_mut().zip(ps.iter()) {
        let vis = {
            let info = tc.st.terms.arg_info(tc.st.terms.dom(e.dom).info);
            visible(info)
        };
        match &p.thing.thing {
            a::Pattern::VarP(x) => {
                let n = x.un_bind();
                if !n.is_null()
                    && (vis
                        || (p.info.origin == agda_syntax::common::Origin::UserWritten
                            && p.thing.name.is_none()))
                {
                    e.name = agda_utils::intern(&n.to_arg_name());
                }
            }
            a::Pattern::AbsurdP(_) if vis => {
                e.name = agda_utils::intern("()");
                continue;
            }
            _ => {}
        }
        // "Andreas, 2016-05-10, issue 1848: if context variable has no name,
        // call it "x"": `_ | visible dom && isNoName y -> "x"`, with
        // `isNoName = isUnderscore = (== "_")` on an `ArgName`. Reached by
        // every pattern the arms above did not rename (a `VarP` with a
        // no-name binder included, as upstream's guard falls through).
        // The name is visible in `getDefinition`'s clause telescopes.
        let renamed_var = matches!(&p.thing.thing, a::Pattern::VarP(x)
            if !x.un_bind().is_null()
                && (vis
                    || (p.info.origin == agda_syntax::common::Origin::UserWritten
                        && p.thing.name.is_none())));
        if !renamed_var && vis && agda_utils::resolve(e.name) == "_" {
            e.name = agda_utils::intern("x");
        }
    }
    out
}

/// `updateProblemRest`: move patterns out of the rest and into the problem, as
/// far as the target type's `Pi`s allow.
fn update_problem_rest(tc: &mut Tc<'_>, st: LHSState) -> TCM<LHSState> {
    let LHSState {
        tel: tel0,
        ip,
        eqs,
        rest,
        target,
        target_mod,
        psplit,
        prio,
    } = st;
    let tel0c = tel0.clone();
    tc.add_context_tele(&tel0c, move |tc| {
        let ps = insert_implicit_patterns_t(
            tc,
            crate::rules::ExpandHidden::ExpandLast,
            rest,
            target,
        )?;
        // `let m = length $ takeWhile (isNothing . A.isProjP) ps`: only the
        // patterns *before* the first projection can be moved into the
        // problem.  A projection pattern eliminates the target rather than an
        // argument of it, and [`split_rest`] is what consumes it, out of
        // `rest`.  (Issue #734: do only the necessary `telView`, so that
        // clause types are preserved as much as possible.)
        let m = ps
            .iter()
            .take_while(|p| !matches!(&p.thing.thing, a::Pattern::ProjP(_)))
            .count();
        // `(TelV gamma b, boundary) <- telViewUpToPathBoundary' m $ unArg a`
        // (`ProblemRest.hs:124`): a path-typed target contributes its
        // interval argument here, as an `IApplyP` in `qs1` below.
        let (gamma, b, boundary) = tel_view_up_to_path_boundary(tc, m, target)?;
        let n = gamma.len();
        for (p, e) in ps.iter().zip(gamma.entries.iter()) {
            let info = tc.st.terms.arg_info(tc.st.terms.dom(e.dom).info).clone();
            if !same_hiding(p, &info) {
                // `setCurrentRange p` (`ProblemRest.hs:126`).
                return at_pattern(tc, Some(p), wrong_hiding_in_lhs);
            }
        }
        let tel1 = use_names_from_pattern(tc, &ps[..n], &gamma);
        let (ps1, ps2) = ps.split_at(n);

        let mut tel = tel0;
        tel.entries.extend(tel1.entries.iter().copied());

        let qs1 = unify::tele_patterns_boundary(tc, &tel1, &boundary);
        let doms = crate::telescope::flatten_tel(&mut tc.st.terms, Tier::Scratch, &tel1);
        let mut new_eqs = Vec::with_capacity(n);
        for (i, p) in ps1.iter().enumerate() {
            let v = tc.st.terms.var(Tier::Scratch, (n - 1 - i) as u32, &[]);
            // ``flattenTel tel1 `useOriginFrom` ps1`` (`ProblemRest.hs:135`):
            // the equation's domain has the pattern's origin, which
            // `noShadowingOfConstructors` reads.
            let dom = {
                let d = tc.st.terms.dom(doms[i]).clone();
                let mut info = tc.st.terms.arg_info(d.info).clone();
                if info.origin == p.info.origin {
                    doms[i]
                } else {
                    info.origin = p.info.origin;
                    let mut d2 = d;
                    d2.info = tc.st.terms.intern_arg_info(info);
                    tc.st.terms.alloc_dom(Tier::Scratch, d2)
                }
            };
            new_eqs.push(ProblemEq {
                pat: p.thing.thing.clone(),
                term: v,
                dom,
            });
        }

        // `tau = raiseS n` on everything that lived in `tel0`.
        let tau = PatSubst::raise(n as u32);
        let mut ip2 = Vec::with_capacity(ip.len() + n);
        for q in ip {
            ip2.push(map_named_arg(tc, q, |tc, q| {
                unify::apply_pat_subst_pattern(tc, &tau, q)
            })?);
        }
        ip2.extend(qs1);
        let mut eqs2 = Vec::with_capacity(eqs.len() + n);
        for e in eqs {
            eqs2.push(apply_pat_subst_eq(tc, &tau, e)?);
        }
        eqs2.extend(new_eqs);

        Ok(LHSState {
            tel,
            ip: ip2,
            eqs: eqs2,
            rest: ps2.to_vec(),
            target: b,
            // `a $> b`: the target keeps its `ArgInfo`.
            target_mod,
            psplit,
            // `_lhsMatchPrio = succ prio`.
            prio: prio + 1,
        })
    })
}

fn map_named_arg<A, B>(
    tc: &mut Tc<'_>,
    x: NamedArg<A>,
    f: impl FnOnce(&mut Tc<'_>, A) -> TCM<B>,
) -> TCM<NamedArg<B>> {
    let info = x.info;
    let name = x.thing.name;
    let thing = f(tc, x.thing.thing)?;
    Ok(agda_syntax::common::Arg::new(
        info,
        agda_syntax::common::Named { name, thing },
    ))
}

fn apply_pat_subst_eq(tc: &mut Tc<'_>, rho: &PatSubst, e: ProblemEq) -> TCM<ProblemEq> {
    if rho.is_id() {
        return Ok(e);
    }
    let s = rho.to_terms(tc)?;
    Ok(ProblemEq {
        pat: e.pat,
        term: apply_subst_term(&mut tc.st.terms, Tier::Scratch, s, e.term),
        dom: apply_subst_dom(&mut tc.st.terms, Tier::Scratch, s, e.dom),
    })
}

/* -------------------------------------------------------------------------- */
/* Simplifying the problem equations                                          */
/* -------------------------------------------------------------------------- */

/// `isSolvedProblem`.
fn is_solved(st: &LHSState) -> bool {
    st.rest.is_empty() && st.eqs.iter().all(|e| is_solved_pat(&e.pat))
}

/// `problemAllVariables`'s `isSolved`.
fn is_solved_pat(p: &a::Pattern) -> bool {
    match p {
        a::Pattern::VarP(_)
        | a::Pattern::WildP(_)
        | a::Pattern::DotP(_)
        | a::Pattern::AbsurdP(_) => true,
        a::Pattern::AsP(q) => is_solved_pat(&q.pattern),
        _ => false,
    }
}

/// Does this equation need a split?
fn needs_split(p: &a::Pattern) -> bool {
    match p {
        a::Pattern::ConP(_) | a::Pattern::LitP(_) | a::Pattern::RecP(_) | a::Pattern::EqualP(_) => {
            true
        }
        a::Pattern::AsP(q) => needs_split(&q.pattern),
        _ => false,
    }
}

/// `asView`, on the abstract pattern alone.
fn strip_as(p: &a::Pattern) -> &a::Pattern {
    match p {
        a::Pattern::AsP(q) => strip_as(&q.pattern),
        _ => p,
    }
}

/// `updateLHSState`: simplify the equations, then take in whatever the newly
/// reduced target type exposes.
fn update_lhs_state(tc: &mut Tc<'_>, mut st: LHSState) -> TCM<LHSState> {
    let tel = st.tel.clone();
    let eqs = std::mem::take(&mut st.eqs);
    st.eqs = tc.add_context_tele(&tel, |tc| update_problem_eqs(tc, eqs))?;
    update_problem_rest(tc, st)
}

/// `updateProblemEqs`: decompose equations between a constructor pattern and a
/// constructor term.
///
/// This is what makes *nested* patterns work: after splitting `x` into `c ys`,
/// the equation `p = c ys` is broken up into one equation per argument, and the
/// loop then splits on those in turn.
fn update_problem_eqs(tc: &mut Tc<'_>, eqs: Vec<ProblemEq>) -> TCM<Vec<ProblemEq>> {
    let mut out = Vec::with_capacity(eqs.len());
    // An explicit worklist: the decomposition is a tree whose depth follows the
    // *term* being matched, not the source text, so it does not go on the Rust
    // stack.
    let mut work: Vec<ProblemEq> = eqs;
    work.reverse();
    while let Some(eq) = work.pop() {
        match &eq.pat {
            a::Pattern::WildP(_) => out.push(eq),
            // `update eq@(ProblemEq p@A.ProjP{} _ _) = typeError $
            //  IllformedProjectionPatternAbstract p`.  A projection in an
            // *argument* position is a user error, not a gap: `update_problem_rest`
            // only ever moves non-projection patterns into the equations, so
            // the only way here is a projection nested inside a constructor
            // pattern.  Upstream's sole raise site for the constructor.
            a::Pattern::ProjP(_) => {
                return crate::rules::type_error(
                    tc,
                    TypeError::IllformedProjectionPatternAbstract,
                )
            }
            a::Pattern::AsP(q) => {
                let x = q.name.clone();
                let inner = q.pattern.clone();
                // `ProblemEq (A.VarP x) v a : update (ProblemEq p' v a)`
                out.push(ProblemEq {
                    pat: a::Pattern::VarP(Box::new(x)),
                    term: eq.term,
                    dom: eq.dom,
                });
                work.push(ProblemEq {
                    pat: inner,
                    term: eq.term,
                    dom: eq.dom,
                });
            }
            // ```haskell
            // _ | A.EqualP{} <- p -> do
            //   itisone <- liftTCM primItIsOne
            //   ifM (tryConversion $ equalTerm (unDom a) v itisone)
            //       (return []) (return [eq])
            // ```
            //
            // This is what **retires** a face-constraint equation.
            // [`partial::split_partial`] replaces the `IsOne` argument by the
            // dot pattern `.itIsOne`, so the equation's term becomes
            // `itIsOne`; the equation has then done its job and is dropped.
            // Without this arm the equation stays, `is_solved_pat` says
            // `EqualP` is unsolved (upstream's `isSolved A.EqualP{} = False
            // -- __IMPOSSIBLE__`), and the split loop tries to split it
            // again — which is exactly what happened before this arm existed:
            // the second attempt found the term was no longer a variable and
            // the whole clause was rejected with "Cannot pattern match on a
            // non-variable".
            //
            // The comparison is a *conversion*, not a syntactic test, because
            // `IsOne φ` is proof-irrelevant: any inhabitant is `itIsOne`.
            a::Pattern::EqualP(_) => {
                let ok = match crate::monad::builtin::get_builtin(
                    tc.st,
                    agda_syntax::builtin::BuiltinId::BuiltinItIsOne,
                ) {
                    None => false,
                    Some(itisone) => {
                        let ty = crate::rules::term::dom_type(tc, eq.dom);
                        crate::conversion::try_conversion(tc, |tc| {
                            crate::conversion::equal_term(tc, ty, eq.term, itisone)
                        })?
                    }
                };
                if !ok {
                    out.push(eq);
                }
            }
            _ => {
                // `update eq@(ProblemEq p v a) = reduce v >>= constructorForm >>= \case`
                // (`Rules/LHS.hs:210`).  The `constructorForm` is load-bearing
                // since whnf ports `reduceNat`: a `Nat` in constructor form now
                // reduces to a *literal*, and without converting it back a
                // `zero`/`suc` pattern never decomposes against it -- which
                // broke `Agda.Builtin.Nat` itself ("Cannot pattern match on a
                // non-variable").
                //
                // Upstream converts uniformly.  Here a constructor pattern, a
                // record pattern and a natural-number literal pattern get it:
                // the last because the `Con` arm below runs `expandLitPattern`
                // on it (`Rules/LHS.hs:224`), so `LitP 0 = 0` becomes
                // `zero = zero` and decomposes, as upstream.  Any other literal
                // pattern is left alone: `constructorForm` only rewrites `Nat`
                // literals, so for those the conversion is the identity.
                let v = crate::reduce::whnf(tc, eq.term)?;
                let nat_lit = matches!(&eq.pat, a::Pattern::LitP(lp)
                    if matches!(lp.literal, agda_syntax::literal::Literal::LitNat(_)));
                let head = if nat_lit || matches!(eq.pat, a::Pattern::ConP(_) | a::Pattern::RecP(_)) {
                    crate::monad::builtin::constructor_form(tc, v.ignore())
                } else {
                    v.ignore()
                };
                match tc.st.terms.view(head) {
                    Term::Con(c, _, es) => {
                        // `p <- expandLitPattern p` (`Rules/LHS.hs:224`): a
                        // natural-number literal meeting a constructor term
                        // becomes its `suc`/`zero` tower.  (Out-of-range
                        // literals are left as they are; `split_arg` reports
                        // them.)
                        let eq = if nat_lit {
                            let pat = crate::rules::with::expand_lit_pattern(tc, eq.pat)?;
                            ProblemEq { pat, ..eq }
                        } else {
                            eq
                        };
                        let es: Vec<Elim> = tc.st.terms.elims(Tier::of(head.raw()), es).to_vec();
                        // `vs = mustAllApplyElims es`, which takes a path
                        // constructor's `IApply x y r` as the argument `r`
                        // (`Syntax/Internal/Elim.hs:71`, `defaultArg r`).
                        let Some(vs) = must_all_apply_elims(tc, &es) else {
                            out.push(eq);
                            continue;
                        };
                        if let a::Pattern::RecP(rp) = &eq.pat {
                            // ```haskell
                            // A.RecP _ _ fs -> do
                            //   axs <- map' argFromDom . recFields . theDef <$> getConstInfo d
                            //   …
                            //   ps <- insertMissingFieldsFail ConORec d (const $ A.WildP empty) fs cxs
                            //   ps <- insertImplicitPatterns ExpandLast ps ctel
                            //   let eqs = zipWith3 ProblemEq (map' namedArg ps) (map' unArg vs) bs
                            //   updates eqs
                            // ```
                            //
                            // `zipWith3` truncates; the argument count is not
                            // re-checked upstream because the field list *is*
                            // the constructor telescope.  A mismatch here
                            // would be a port bug, so it is refused rather
                            // than truncated.
                            let dty = crate::rules::term::dom_type(tc, eq.dom);
                            let Some((d, _pars, cty)) = fully_applied_con_type(tc, c, dty)? else {
                                out.push(eq);
                                continue;
                            };
                            // `disambiguateRecordFields (map' _nameFieldA fs)
                            // (map' unArg axs)`, issue #3122.
                            if let Some(Defn::Record(rd)) = crate::opacity::visible_defn(tc.st, &tc.env, d) {
                                let axs: Vec<QNameId> = rd.fields.iter().map(|f| f.thing).collect();
                                let cxs: Vec<&agda_syntax::concrete::name::Name> =
                                    rp.fields.iter().map(|f| &f.name).collect();
                                crate::interaction::highlighting::disambiguate_record_fields(tc, &cxs, &axs);
                            }
                            let ps = insert_missing_fields_pat(tc, d, &rp.fields)?;
                            let (ctel, _) = pi_view(tc, usize::MAX, cty)?;
                            let dt = dummy_type(tc);
                            let shape =
                                crate::telescope::tele_pi(&mut tc.st.terms, Tier::Scratch, &ctel, dt);
                            let ps = insert_implicit_patterns_t(
                                tc,
                                crate::rules::ExpandHidden::ExpandLast,
                                ps,
                                shape,
                            )?;
                            if ps.len() != vs.len() {
                                return Err(TCErr::NotImplemented(
                                    "a record pattern whose fields do not line up with \
                                     the constructor's arguments",
                                ));
                            }
                            let bs = inst_tel(tc, &ctel, &vs);
                            for (i, p) in ps.iter().enumerate().rev() {
                                work.push(ProblemEq {
                                    pat: p.thing.thing.clone(),
                                    term: vs[i].1,
                                    dom: bs[i],
                                });
                            }
                            continue;
                        }
                        let a::Pattern::ConP(cp) = &eq.pat else {
                            // A literal pattern against a constructor term
                            // stays put for `splitLit`.
                            out.push(eq);
                            continue;
                        };
                        let dty = crate::rules::term::dom_type(tc, eq.dom);
                        let Some((d, pars, cty)) = fully_applied_con_type(tc, c, dty)? else {
                            out.push(eq);
                            continue;
                        };
                        let (c2, _) = disambiguate_constructor(tc, &cp.name, d, &pars)?;
                        if c2 != c {
                            // Agda issue #3014: keep the equation so that the
                            // mismatch is reported properly later.
                            out.push(eq);
                            continue;
                        }
                        // `TelV ctel _ <- telViewPath b`: a path
                        // constructor's interval arguments are part of it.
                        let (ctel, _, _) = tel_view_up_to_path_boundary(tc, usize::MAX, cty)?;
                        let dt = dummy_type(tc);
                        let shape =
                            crate::telescope::tele_pi(&mut tc.st.terms, Tier::Scratch, &ctel, dt);
                        let ps = insert_implicit_patterns_t(
                            tc,
                            crate::rules::ExpandHidden::ExpandLast,
                            cp.args.to_vec(),
                            shape,
                        )?;
                        check_constructor_args(tc, c, &ps, &vs)?;
                        // `instTel ctel (map unArg vs)`: the argument types,
                        // each instantiated by the arguments before it.
                        let bs = inst_tel(tc, &ctel, &vs);
                        for (i, p) in ps.iter().enumerate().rev() {
                            work.push(ProblemEq {
                                pat: p.thing.thing.clone(),
                                term: vs[i].1,
                                dom: bs[i],
                            });
                        }
                    }
                    Term::Lit(l) => {
                        // `Lit l | A.LitP _ l' <- p, l == l' -> return []`
                        if let a::Pattern::LitP(lp) = &eq.pat {
                            let l2 = tc.st.terms.intern_literal(lp.literal.clone());
                            if l2 == l {
                                continue;
                            }
                        }
                        out.push(eq);
                    }
                    _ => out.push(eq),
                }
            }
        }
    }
    Ok(out)
}

/// `mustAllApplyElims` (`Syntax/Internal/Elim.hs:66`): every `Apply`, and an
/// `IApply _ _ r` as `defaultArg r`; `None` for a projection (upstream's
/// `__IMPOSSIBLE__`, here left to the caller's fallback).
fn must_all_apply_elims(
    tc: &mut Tc<'_>,
    es: &[Elim],
) -> Option<Vec<(crate::syntax_internal::ArgInfoId, TermId)>> {
    let mut out = Vec::with_capacity(es.len());
    for e in es {
        match *e {
            Elim::Apply(i, t) => out.push((i, t)),
            Elim::IApply(_, _, r) => {
                let i = tc.st.terms.intern_arg_info(common_default_arg_info());
                out.push((i, r));
            }
            Elim::Proj(..) => return None,
        }
    }
    Some(out)
}

/// A `Type` standing for "the body does not matter"; only its `Pi` spine is
/// read back, by [`insert_implicit_patterns_t`].
pub(crate) fn dummy_type(tc: &mut Tc<'_>) -> Type {
    let s = tc.st.terms.dummy_s(Tier::Scratch, agda_utils::intern("lhsDummy"));
    let t = tc
        .st
        .terms
        .dummy(Tier::Scratch, agda_utils::intern("lhsDummy"), &[]);
    Type { sort: s, term: t }
}

/// `checkArgs` from `updateProblemEqs`: count *and* hiding (Agda issue #3074).
fn check_constructor_args(
    tc: &mut Tc<'_>,
    c: crate::syntax_internal::ConHeadId,
    ps: &[NamedArg<a::Pattern>],
    vs: &[(crate::syntax_internal::ArgInfoId, TermId)],
) -> TCM<()> {
    // Pairwise first: a hiding mismatch before the shorter list ends is
    // `WrongHidingInLHS` at that pattern.
    for (p, (vi, _)) in ps.iter().zip(vs.iter()) {
        let info = tc.st.terms.arg_info(*vi).clone();
        if !same_hiding(p, &info) {
            return at_pattern(tc, Some(p), wrong_hiding_in_lhs);
        }
    }
    if ps.len() != vs.len() {
        // `Rules/LHS.hs:245`/`247`: both arms of `checkArgs`' length mismatch
        // are `WrongNumberOfConstructorArguments (conName c) _ _`, differing
        // only in the counts they print; too many patterns is raised at the
        // first extra one.  Was a `GenericError` with the counts spelled into
        // the text, which `agda-cli` will not tag; the three goldens are
        // `WrongNumberOfConstructorArguments`, `Issue1202` and `Issue2935`.
        let q = tc.st.terms.con_head(c).name;
        return at_pattern(tc, ps.get(vs.len()), |tc| {
            crate::rules::type_error(tc, TypeError::WrongNumberOfConstructorArguments(q))
        });
    }
    Ok(())
}

/// `instTel`: the domains of `tel`, each instantiated by the arguments before
/// it.
fn inst_tel(
    tc: &mut Tc<'_>,
    tel: &Telescope,
    args: &[(crate::syntax_internal::ArgInfoId, TermId)],
) -> Vec<DomId> {
    let mut out = Vec::with_capacity(tel.len());
    for (j, e) in tel.entries.iter().enumerate() {
        if j == 0 {
            out.push(e.dom);
            continue;
        }
        // Entry `j` lives under the first `j` binders; substitute the first `j`
        // arguments, innermost first.
        let mut us: Vec<TermId> = args[..j].iter().map(|(_, u)| *u).collect();
        us.reverse();
        let rho = crate::substitute::parallel_s(&mut tc.st.terms, &us);
        out.push(apply_subst_dom(&mut tc.st.terms, Tier::Scratch, rho, e.dom));
    }
    out
}

/* -------------------------------------------------------------------------- */
/* Data types and constructors                                                */
/* -------------------------------------------------------------------------- */

/// `DataOrRecord`, the bit [`is_data_or_record_type`] returns alongside the
/// name.  Upstream's `IsRecord` carries the record's induction and eta, which
/// this port reads back off the `Definition` at the one place that needs them
/// ([`check_matching_allowed`]) rather than carrying a second copy.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum DataOrRecord {
    IsData,
    IsRecord,
}

/// `isDataOrRecordType` (`Rules/LHS.hs:1667`): the name, its parameters and its
/// indices, and which of the two it is.
///
/// A record's arguments are **all** parameters and it has no indices —
/// upstream's `pars = mustAllApplyElims es; return (IsRecord …, d, s, pars, [])`
/// — which is why the split is not `dd.n_pars` for both.
///
/// # What this does not reproduce
///
/// Upstream returns the type's *principal* sort as well (issue #7503: `dataSort`
/// for a `data`, `shouldBeSort (defType d `piApplyM` pars)` for a record) and
/// `checkSortOfSplitVar` reads it in place of the sort recorded on `a`.  It is
/// not returned here; [`check_prop_split`] reads the universe of it directly
/// ([`principal_univ`]), which is the only part that check consults.
pub(crate) fn is_data_or_record_type(
    tc: &mut Tc<'_>,
    a: Type,
) -> TCM<Option<(DataOrRecord, QNameId, Vec<TermId>, Vec<TermId>)>> {
    let b = crate::reduce::whnf(tc, a.term)?;
    let head = b.ignore();
    let Term::Def(d, es) = tc.st.terms.view(head) else {
        return Ok(None);
    };
    let es: Vec<Elim> = tc.st.terms.elims(Tier::of(head.raw()), es).to_vec();
    let Some(args) = crate::conversion::all_apply_elims(&es) else {
        return Ok(None);
    };
    // `getConstInfo d`, which hides an `abstract` type that is not accessible
    // here behind `AbstractDefn`.
    let Some(def) = tc
        .st
        .def_id(d)
        .and_then(|i| crate::opacity::visible_def(tc.st, &tc.env, i))
    else {
        return Ok(None);
    };
    match &def.the_def {
        // "Issue #2253: the data type could be abstract."
        // `AbstractDefn{} -> hardTypeError $ SplitOnAbstract d` (`Rules/LHS.hs:1692`).
        Defn::AbstractDefn(_) => crate::rules::type_error(tc, TypeError::SplitOnAbstract(d)),
        Defn::Datatype(dd) => {
            // `whenM (isInterval a) $ hardTypeError =<< notData`
            // (`Rules/LHS.hs:1681`).  `BUILTIN INTERVAL` is a `BuiltinData`
            // whose constructors are `i0`/`i1`, so without this a clause
            // `f i0 = …; f i1 = …` splits the interval like a `Bool` --
            // `test/Fail/NoSplitInterval`, which `agda` rejects.
            //
            // `isInterval t = case unEl t of Def q [] -> Just q == mInterval`
            // (`Primitive/Cubical/Base.hs`), on the reduced type.
            if args.is_empty() && tc.st.cubical_names().interval == Some(d) {
                // `notData = SplitError . NotADatatype <$> buildClosure a0`.
                let t = tc.st.terms.promote_ty(a);
                return crate::rules::type_error(
                    tc,
                    TypeError::SplitError(crate::monad::base::SplitError::NotADatatype(t)),
                );
            }
            let n = (dd.n_pars as usize).min(args.len());
            let pars: Vec<TermId> = args[..n].iter().map(|(_, u)| *u).collect();
            let ixs: Vec<TermId> = args[n..].iter().map(|(_, u)| *u).collect();
            Ok(Some((DataOrRecord::IsData, d, pars, ixs)))
        }
        Defn::Record(_) => {
            let pars: Vec<TermId> = args.iter().map(|(_, u)| *u).collect();
            Ok(Some((DataOrRecord::IsRecord, d, pars, Vec::new())))
        }
        _ => Ok(None),
    }
}

/// `getFullyAppliedConType` (`Datatypes.hs:101`): the data **or record** type,
/// its parameters, and the constructor's type applied to them.
///
/// ```haskell
/// getFullyAppliedConType c t = do
///   c <- fromRight __IMPOSSIBLE__ <$> getConHead (conName c)
///   cdef <- getConstInfo $ conName c
///   let ctype = defType cdef
///       cdata = conData $ theDef cdef
///       npars = conPars $ theDef cdef
///   case unEl t of
///     Def d es | d == cdata -> do
///       dt <- defType <$> getConstInfo d
///       let pars = mustAllApplyElims $ take npars es
///       ctPars <- ctype `piApplyM` pars
///       return $ Just ((d, dt, pars), ctPars)
///     _ -> return Nothing
/// ```
///
/// Ported as written: `conData`/`conPars` come off the *constructor*, and the
/// type is only asked whether it is headed by that data or record name.  This
/// is uniform in data and record (a record's `conPars` is all its
/// arguments).
///
/// It used to go through [`is_data_or_record_type`] instead, which is the
/// *splitting* question and carries the splitting refusals: `isInterval`'s
/// `NotADatatype` (`Rules/LHS.hs:1681`) and `SplitOnAbstract`.  So
/// `checkInternal` of a term mentioning `i0` — e.g. the with-function type
/// built from a goal containing `transp (λ i → P i) i0 false` — raised
/// `SplitError.NotADatatype` where `agda` accepts (ccl
/// `Cubical.Data.Bool.Properties` `categorize`).  `i0`/`i1` are constructors
/// of the builtin data type `I`, and `getFullyAppliedConType` treats them
/// like any other.
///
/// The type is put in weak head normal form first; upstream's callers pass a
/// reduced type, and the head is all that is read.
pub(crate) fn fully_applied_con_type(
    tc: &mut Tc<'_>,
    c: crate::syntax_internal::ConHeadId,
    a: Type,
) -> TCM<Option<(QNameId, Vec<TermId>, Type)>> {
    let cname = tc.st.terms.con_head(c).name;
    let Some(cdef) = tc.st.def_id(cname).and_then(|i| tc.st.definition(i)) else {
        return Ok(None);
    };
    let Defn::Constructor(cd) = &cdef.the_def else {
        return Ok(None);
    };
    let cdata = cd.data_name;
    let npars = cd.n_pars as usize;
    let cty = cdef.ty.get();
    let head = crate::reduce::whnf(tc, a.term)?.ignore();
    let Term::Def(d, es) = tc.st.terms.view(head) else {
        return Ok(None);
    };
    if d != cdata {
        return Ok(None);
    }
    let es: Vec<Elim> = tc.st.terms.elims(Tier::of(head.raw()), es).to_vec();
    // `mustAllApplyElims $ take npars es`: a projection among the parameters
    // is `__IMPOSSIBLE__` upstream; here it is "not a constructor type".
    let Some(args) = crate::conversion::all_apply_elims(&es[..npars.min(es.len())]) else {
        return Ok(None);
    };
    let pars: Vec<TermId> = args.iter().map(|(_, u)| *u).collect();
    let Some(b) = crate::telescope::pi_apply(&mut tc.st.terms, Tier::Scratch, cty, &pars) else {
        return Ok(None);
    };
    Ok(Some((d, pars, b)))
}

/// `disambiguateConstructor`: pick the alternative that builds `d`.
///
/// Upstream tries each alternative by *type checking* it and keeps the ones
/// that work, reporting `AmbiguousConstructor` when several do.  Here the only
/// filter is the data type, which is enough whenever the alternatives come from
/// different data types — and when it is not, the split is refused rather than
/// guessed at.
/// `getRecordConstructor d pars a` (`TypeChecking/Records.hs`):
///
/// ```haskell
/// getRecordConstructor d pars a = do
///   con <- (theDef <$> getConstInfo d) >>= \case
///     Record{recConHead = con} -> return $ killRange con
///     _ -> typeError $ ShouldBeRecordType a
///   b <- (`piApply` pars) . defType <$> getConstInfo (conName con)
///   return (con, b)
/// ```
fn get_record_constructor(
    tc: &mut Tc<'_>,
    d: QNameId,
    pars: &[TermId],
    a: Type,
) -> TCM<(crate::syntax_internal::ConHeadId, Type)> {
    if tc.st.def_id(d).is_none() {
        return Err(TCErr::NotImplemented(
            "a record pattern at a type with no Definition in the signature",
        ));
    }
    // `getConstInfo d` is mode-sensitive: an abstract record seen from outside
    // its block is an `AbstractDefn`, and so `ShouldBeRecordType`.
    let con = match crate::opacity::visible_defn(tc.st, &tc.env, d) {
        Some(Defn::Record(rd)) => rd.con_head,
        _ => {
            let p = tc.st.terms.promote_ty(a);
            return crate::rules::type_error(tc, TypeError::ShouldBeRecordType(p));
        }
    };
    let cq = tc.st.terms.con_head(con).name;
    let Some(cdef) = tc.st.def_id(cq).and_then(|i| tc.st.definition(i)) else {
        return Err(TCErr::NotImplemented(
            "a record constructor with no Definition in the signature",
        ));
    };
    let cty = cdef.ty.get();
    let Some(b) = crate::telescope::pi_apply(&mut tc.st.terms, Tier::Scratch, cty, pars) else {
        return crate::monad::base::impossible();
    };
    Ok((con, b))
}

/// `insertMissingFieldsFail ConORec d (const $ A.WildP empty) fs axs`
/// (`TypeChecking/Records.hs`), for a record *pattern*.
///
/// The given fields in the record declaration's order, each a named argument
/// if its field is hidden (Agda issue #2494: `insertImplicitPatterns` places a
/// hidden field by that name).  An omitted *visible* field becomes a wildcard
/// with origin `Inserted`; an omitted hidden or instance field is left out
/// and `insertImplicitPatterns` supplies it.
///
/// The `Fail` variant turns `orderFields`' two warnings into errors:
/// `TooManyFields` (a name the record does not have) and `DuplicateFields`.
/// `TooManyFields` is [`TypeError::TooManyFields`]; `DuplicateFields` has no
/// `TypeError` constructor here and is a `GenericError` (exit 86) with
/// upstream's sense.
pub(crate) fn insert_missing_fields_pat(
    tc: &mut Tc<'_>,
    d: QNameId,
    fs: &[agda_syntax::concrete::FieldAssignment<a::Pattern>],
) -> TCM<Vec<NamedArg<a::Pattern>>> {
    let fields: Vec<agda_syntax::common::Arg<QNameId>> = {
        // Mode-sensitive, as `getConstInfo` is (see `get_record_constructor`).
        match crate::opacity::visible_defn(tc.st, &tc.env, d) {
            Some(Defn::Record(rd)) => rd.fields.to_vec(),
            _ => {
                return Err(TCErr::NotImplemented(
                    "a record pattern at a type that is not a visible record",
                ))
            }
        }
    };
    let axs: Vec<(agda_syntax::common::ArgInfo, agda_syntax::concrete::Name)> = fields
        .iter()
        .map(|f| (f.info.clone(), tc.st.terms.qname(f.thing).name.concrete.clone()))
        .collect();
    insert_missing_fields_pat_axs(tc, d, fs, &axs)
}

/// [`insert_missing_fields_pat`] with the field list `axs` given, each field's
/// concrete name with the `ArgInfo` its argument gets: `insertMissingFieldsFail
/// ConORec d (const $ A.WildP empty) fs axs` as `transferOrigins` calls it,
/// with `axs = map' (nameConcrete . qnameName . unArg) (conFields c)
/// `withArgsFrom` qs`.
pub(crate) fn insert_missing_fields_pat_axs(
    tc: &mut Tc<'_>,
    d: QNameId,
    fs: &[agda_syntax::concrete::FieldAssignment<a::Pattern>],
    axs: &[(agda_syntax::common::ArgInfo, agda_syntax::concrete::Name)],
) -> TCM<Vec<NamedArg<a::Pattern>>> {
    // `alien = filter (not . hasElem xs . fst) fs`: `TooManyFields`.
    for g in fs {
        if !axs.iter().any(|(_, cn)| *cn == g.name) {
            return crate::rules::type_error(tc, TypeError::TooManyFields(d));
        }
    }
    // `(uniq, duplicate) = nubAndDuplicatesOn fst fs`: `DuplicateFields`.
    for (i, g) in fs.iter().enumerate() {
        if fs[..i].iter().any(|h| h.name == g.name) {
            return crate::rules::generic_error(
                tc,
                format!("Duplicate field in record pattern: {}", g.name),
            );
        }
    }
    let mut out: Vec<NamedArg<a::Pattern>> = Vec::with_capacity(axs.len());
    for (ax, cn) in axs {
        match fs.iter().find(|g| g.name == *cn) {
            // `arg x e = … nameIfHidden a e <$ a`.
            Some(g) => {
                let named = if visible(ax) {
                    unnamed(g.expr.clone())
                } else {
                    agda_syntax::common::named(
                        agda_syntax::common::WithOrigin::new(
                            agda_syntax::common::Origin::Inserted,
                            agda_syntax::common::Ranged::new(
                                agda_syntax::position::HasRange::range(&g.name),
                                agda_utils::intern(&cn.to_string()),
                            ),
                        ),
                        g.expr.clone(),
                    )
                };
                out.push(agda_syntax::common::Arg::new(ax.clone(), named));
            }
            // `fill ax | visible ax = Just $ setOrigin Inserted $ unnamed .
            // placeholder <$> ax; | otherwise = Nothing`.
            None if visible(ax) => {
                let mut info = ax.clone();
                info.origin = agda_syntax::common::Origin::Inserted;
                let wild = a::Pattern::WildP(Box::new(agda_syntax::info::pat_no_range()));
                out.push(agda_syntax::common::Arg::new(info, unnamed(wild)));
            }
            None => {}
        }
    }
    Ok(out)
}

/// `canonicalName` (`TypeChecking/Monad/Signature.hs`): follow a module
/// application copy of a data or record type back to its original, through
/// the copy's `dataClause`/`recClause` body `Def d' _`.  A constructor goes to
/// its `conSrcCon`.  Anything else is its own canonical name.
fn canonical_name(tc: &mut Tc<'_>, mut x: QNameId) -> TCM<QNameId> {
    // A copy chain is as long as the user's chain of module applications.
    for _ in 0..10_000 {
        let Some(def) = tc
            .st
            .def_id(x)
            .and_then(|i| crate::opacity::visible_def(tc.st, &tc.env, i))
        else {
            return Ok(x);
        };
        let body = match &def.the_def {
            Defn::Constructor(cd) => return Ok(tc.st.terms.con_head(cd.src_con).name),
            Defn::Datatype(dd) => dd.clause.as_ref().and_then(|c| c.body),
            Defn::Record(rd) => rd.clause.as_ref().and_then(|c| c.body),
            _ => return Ok(x),
        };
        let Some(body) = body else {
            return Ok(x);
        };
        // `extract (Def x _) = x; extract _ = __IMPOSSIBLE__`.
        let Term::Def(y, _) = tc.st.terms.view(body) else {
            return crate::monad::base::impossible();
        };
        x = y;
    }
    Err(TCErr::NotImplemented("canonicalName: a copy chain did not end"))
}

/// `checkConstructorParameters c d pars` / `checkParameters dc d pars`
/// (`Rules/LHS.hs:2054-2083`): the data type behind the constructor `c` may be
/// a module application copy with some parameters already fixed (Agda issues
/// #279 and #1975).  `reduce (Def dc [])` exposes them, and they must equal a
/// prefix of `pars`.
///
/// Upstream compares at `typeOfConst d`.  The terms here are closed (`vs` and
/// `pars` both include any module parameters), so the closed type of `d` is
/// the one that matches them; outside a parameterised module the two are the
/// same.
fn check_constructor_parameters(
    tc: &mut Tc<'_>,
    dc: QNameId,
    d: QNameId,
    pars: &[TermId],
) -> TCM<()> {
    let head = tc.st.terms.def(Tier::Scratch, dc, &[]);
    let a = crate::reduce::reduce(tc, head)?;
    let Term::Def(_, _) = tc.st.terms.view(a) else {
        return crate::monad::base::impossible();
    };
    let es: Vec<Elim> = tc.st.terms.spine(a).to_vec();
    let Some(vs) = crate::conversion::all_apply_elims(&es) else {
        return crate::monad::base::impossible();
    };
    if vs.is_empty() {
        return Ok(());
    }
    if vs.len() > pars.len() {
        return Err(TCErr::NotImplemented(
            "checkParameters: the constructor's data type fixes more parameters than the target has",
        ));
    }
    let Some(t) = tc
        .st
        .def_id(d)
        .and_then(|i| crate::opacity::visible_def(tc.st, &tc.env, i))
        .map(|def| def.ty.get())
    else {
        return Err(TCErr::NotImplemented("checkParameters: the data type has no definition here"));
    };
    let ps: Vec<(crate::syntax_internal::ArgInfoId, TermId)> =
        vs.iter().zip(pars.iter()).map(|((i, _), p)| (*i, *p)).collect();
    let v = tc.st.terms.def(Tier::Scratch, d, &[]);
    crate::conversion::elims::compare_args(tc, &[], &[], t, v, &vs, &ps)
}

/// One candidate that survived `tryCon`: its original constructor head, the
/// original constructor's type at the parameters, and whether its
/// `checkConstructorParameters` was run *allowing* constraints (upstream's
/// `Just st`; the state itself is recomputed on demand, see below).
struct DisambFit {
    q: QNameId,
    dc: QNameId,
    con: crate::syntax_internal::ConHeadId,
    con_name: QNameId,
    ty: Type,
    constrained: bool,
}

/// `disambiguateConstructor ambC d pars` (`Rules/LHS.hs:1885-2052`).
///
/// Which constructor a pattern means decides what the clause matches, so a
/// wrong choice is a coverage or matching wrong accept.  This follows
/// upstream step for step:
///
/// 1. `d <- canonicalName d`; `cons` are its constructors;
/// 2. `tryCon` per candidate: abstract and not accessible is
///    `AbstractConstructorNotInScope`; a source constructor (`conSrcCon`) not
///    in `cons` is `ConstructorPatternInWrongDatatype`; otherwise
///    `checkConstructorParameters` must succeed, and the type is the
///    *original* constructor's (`getConInfo con`) applied to `pars`;
/// 3. `dedupCons`: group by original constructor and drop candidates of
///    equal type;
/// 4. first without constraints (`nonConstraining`), then allowing them;
///    a single survivor wins, otherwise the errors are upstream's.
///
/// # Where this differs, and in which direction
///
/// * Upstream keeps the state `localTCStateSaving` returned for each
///   constrained candidate and `putTC`s the winner's.  The journal here cannot
///   hold two diverging states, so each candidate's check is rolled back and
///   the winner's is *re-run* and kept.  `checkConstructorParameters` is a
///   conversion check, so re-running it yields the same solution.
/// * A candidate this port cannot evaluate (no `Definition` in the signature,
///   or a `Defn` that is not a constructor) makes the whole disambiguation a
///   refusal.  Upstream would have counted it as a candidate one way or the
///   other, and guessing which way could pick a different constructor.
pub(crate) fn disambiguate_constructor(
    tc: &mut Tc<'_>,
    amb: &a::name::AmbiguousQName,
    d: QNameId,
    pars: &[TermId],
) -> TCM<(crate::syntax_internal::ConHeadId, Type)> {
    let d = canonical_name(tc, d)?;
    // `dataCons def` / `[conName $ recConHead def]`.
    let cons: Vec<QNameId> = match tc
        .st
        .def_id(d)
        .and_then(|i| crate::opacity::visible_def(tc.st, &tc.env, i))
        .map(|def| def.the_def.clone())
    {
        Some(Defn::Datatype(dd)) => dd.cons.to_vec(),
        Some(Defn::Record(rd)) => vec![tc.st.terms.con_head(rd.con_head).name],
        _ => return crate::monad::base::impossible(),
    };
    let cs: Vec<QNameId> = amb
        .get_ambiguous()
        .iter()
        .map(|q| tc.st.terms.intern_qname(q.clone()))
        .collect();

    // The parts of `tryCon` that do not depend on the round.
    enum Pre {
        Fails(TCErr),
        Cand {
            q: QNameId,
            dc: QNameId,
            con: crate::syntax_internal::ConHeadId,
            con_name: QNameId,
        },
    }
    let mut pres: Vec<Pre> = Vec::with_capacity(cs.len());
    for &q in &cs {
        let def = match tc
            .st
            .def_id(q)
            .and_then(|i| crate::opacity::get_const_info(tc.st, &tc.env, i))
        {
            Some(Ok(def)) => def.the_def.clone(),
            // `Left SigAbstract -> abstractConstructor c`.
            Some(Err(crate::opacity::SigAbstract)) => {
                let e = crate::rules::type_error::<()>(tc, TypeError::AbstractConstructorNotInScope(q))
                    .expect_err("type_error always fails");
                pres.push(Pre::Fails(e));
                continue;
            }
            None => {
                return Err(TCErr::NotImplemented(
                    "a constructor pattern candidate with no Definition in this port's signature",
                ))
            }
        };
        let Defn::Constructor(cd) = def else {
            return Err(TCErr::NotImplemented(
                "a constructor pattern candidate whose definition is not a constructor",
            ));
        };
        let con = cd.src_con;
        let con_name = tc.st.terms.con_head(con).name;
        // `unless (conName con `elem` cons) $ wrongDatatype c d`.
        if !cons.contains(&con_name) {
            let e = crate::rules::type_error::<()>(
                tc,
                TypeError::ConstructorPatternInWrongDatatype(q, d),
            )
            .expect_err("type_error always fails");
            pres.push(Pre::Fails(e));
            continue;
        }
        pres.push(Pre::Cand {
            q,
            dc: cd.data_name,
            con,
            con_name,
        });
    }

    // `cType <- (`piApply` pars) . defType <$> getConInfo con`.
    let con_type = |tc: &mut Tc<'_>, con_name: QNameId| -> TCM<Type> {
        let Some(t) = tc
            .st
            .def_id(con_name)
            .and_then(|i| crate::opacity::visible_def(tc.st, &tc.env, i))
            .map(|def| def.ty.get())
        else {
            return Err(TCErr::NotImplemented(
                "the original constructor of a pattern candidate has no Definition here",
            ));
        };
        match crate::telescope::pi_apply(&mut tc.st.terms, Tier::Scratch, t, pars) {
            Some(b) => Ok(b),
            None => crate::monad::base::impossible(),
        }
    };

    // Run one candidate's `checkConstructorParameters` under `suspendErrors`,
    // rolling it back either way.  `constraints_ok = false` is
    // `nonConstraining = dontAssignMetas . noConstraints`.
    let try_chk = |tc: &mut Tc<'_>, dc: QNameId, constraints_ok: bool| -> TCM<Result<(), TCErr>> {
        let mark = tc.st.undo_mark();
        let r = if constraints_ok {
            check_constructor_parameters(tc, dc, d, pars)
        } else {
            crate::constraints::non_constraining(tc, |tc| {
                check_constructor_parameters(tc, dc, d, pars)
            })
        };
        // `Nothing <$ nonConstraining chk` under `suspendErrors` keeps what a
        // successful check did (`catchError` resets the state on an error
        // only): the problem id it drew stays drawn, as upstream's `fresh`
        // does.  `localTCStateSaving chk` always restores.
        if r.is_ok() && !constraints_ok {
            tc.st.commit(mark);
        } else {
            tc.st.rollback(mark);
        }
        match r {
            Ok(()) => Ok(Ok(())),
            Err(e @ TCErr::NotImplemented(_)) => Err(e),
            Err(e) => Ok(Err(e)),
        }
    };

    let mut first_err: Option<TCErr> = None;
    for constraints_ok in [false, true] {
        let mut errs: Vec<TCErr> = Vec::new();
        let mut fits: Vec<DisambFit> = Vec::new();
        for p in &pres {
            match p {
                Pre::Fails(e) => errs.push(e.clone()),
                Pre::Cand { q, dc, con, con_name } => match try_chk(tc, *dc, constraints_ok)? {
                    Err(e) => errs.push(e),
                    Ok(()) => {
                        let ty = con_type(tc, *con_name)?;
                        fits.push(DisambFit {
                            q: *q,
                            dc: *dc,
                            con: *con,
                            con_name: *con_name,
                            ty,
                            constrained: constraints_ok,
                        });
                    }
                },
            }
        }
        // `dedupCons`: group by the original constructor, then `nubM` each
        // group on the types.  Two constrained candidates are never equal
        // ("If the state has diverged into two states we give up").
        let mut groups: Vec<Vec<DisambFit>> = Vec::new();
        for f in fits {
            match groups.iter_mut().find(|g| g[0].con_name == f.con_name) {
                None => groups.push(vec![f]),
                Some(g) => {
                    let mut dup = false;
                    for h in g.iter() {
                        if !(h.constrained || f.constrained) {
                            let (a1, a2) = (h.ty, f.ty);
                            if crate::conversion::try_conversion(tc, |tc| {
                                crate::conversion::equal_type(tc, a1, a2)
                            })? {
                                dup = true;
                                break;
                            }
                        }
                    }
                    if !dup {
                        g.push(f);
                    }
                }
            }
        }
        if groups.len() == 1 && groups[0].len() == 1 {
            let w = groups.pop().expect("one group").pop().expect("one member");
            // `whenJust mst putTC`: re-run the winner's check, keeping it.
            if w.constrained {
                check_constructor_parameters(tc, w.dc, d, pars)?;
            }
            // `when (isAmbiguous ambC) $ liftTCM $ storeDisambiguatedConstructor
            // (conInductive c) c0` (`Rules/LHS.hs:1957-1958`): `c0` is the
            // occurrence, with its range.
            if amb.is_ambiguous() {
                let c0 = amb.get_ambiguous().into_iter().find(|q| tc.st.terms.intern_qname(q.clone()) == w.q);
                if let Some(c0) = c0 {
                    let ind = tc.st.terms.con_head(w.con).inductive;
                    crate::interaction::highlighting::store_disambiguated_constructor(tc, ind, &c0);
                }
            }
            return Ok((w.con, w.ty));
        }
        if !constraints_ok {
            // `tryDisambiguate False d cons $ \ _ -> tryDisambiguate True …`.
            continue;
        }
        if first_err.is_none() {
            first_err = errs.into_iter().next();
        }
        return match groups.len() {
            // `(err:_, []) -> throwError err`.
            0 => match first_err {
                Some(e) => Err(e),
                None => crate::monad::base::impossible(),
            },
            // `(_, [_]) -> typeError $ CantResolveOverloadedConstructorsTargetingSameDatatype d cs`.
            1 => crate::rules::type_error(
                tc,
                TypeError::CantResolveOverloadedConstructorsTargetingSameDatatype(d),
            ),
            // `AmbiguousConstructor c (conName <$> …)`.
            _ => crate::rules::type_error(tc, TypeError::AmbiguousConstructor(groups[0][0].q)),
        };
    }
    crate::monad::base::impossible()
}

/* -------------------------------------------------------------------------- */
/* The split loop                                                             */
/* -------------------------------------------------------------------------- */

/// `checkLHS`.  A `loop`, not recursion: see the module documentation.
///
/// # `updateModality`
///
/// ```haskell
/// checkLHS mf = updateModality checkLHS_ where
///  updateModality cont = \st@(LHSState tel ip problem target psplit _ _prio) -> do
///       let m = getModality target
///       applyModalityToContext m $ cont st
/// ```
///
/// `checkLHS_` calls `checkLHS` again on the split state, so each iteration
/// opens one more `applyModalityToContext` layer around everything after it:
/// the later splits, and once the problem is solved, the continuation.  This
/// loop records the layers in `mods` (one per iteration, the target modality
/// of the state it starts from) and runs each round of splits under all of
/// them; the caller runs the continuation under the final list.
fn check_lhs(
    tc: &mut Tc<'_>,
    mf: LetOrClause,
    mut st: LHSState,
    mods: &mut Vec<agda_syntax::common::Modality>,
) -> TCM<LHSState> {
    // One iteration per split, and a split always removes one non-variable
    // pattern, so the bound is the number of constructor/literal patterns
    // written.  The counter is belt and braces against a bug turning into a
    // hang.
    let mut fuel: u32 = 100_000;
    loop {
        mods.push(st.target_mod.clone());
        if is_solved(&st) {
            return Ok(st);
        }
        // ```haskell
        // unlessM (optPatternMatching <$> getsTC getPragmaOptions) $
        //   unless (problemAllVariables problem) $
        //     typeError NeedOptionPatternMatching
        // ```
        // (`Rules/LHS.hs:1017`).  `problemAllVariables` reads the rest
        // patterns too, where a projection pattern is `__IMPOSSIBLE__`; that
        // one is a refusal here.
        if !tc.st.pragma_options().pattern_matching {
            if st.rest.iter().any(|p| {
                matches!(
                    p.thing.thing,
                    a::Pattern::ProjP(..) | a::Pattern::DefP(..) | a::Pattern::WithP(..)
                )
            }) {
                return Err(TCErr::NotImplemented(
                    "--no-pattern-matching with a copattern (problemAllVariables' \
                     __IMPOSSIBLE__ arm)",
                ));
            }
            let all_vars = st.eqs.iter().all(|e| is_solved_pat(&e.pat))
                && st.rest.iter().all(|p| is_solved_pat(&p.thing.thing));
            if !all_vars {
                return crate::rules::type_error(tc, TypeError::NeedOptionPatternMatching);
            }
        }
        fuel = fuel.checked_sub(1).unwrap_or(0);
        if fuel == 0 {
            return Err(TCErr::NotImplemented("left-hand side split did not terminate"));
        }
        let candidates: Vec<usize> = (0..st.eqs.len())
            .filter(|k| needs_split(&st.eqs[*k].pat))
            .collect();
        let mut first_err: Option<TCErr> = None;
        let mut next: Option<LHSState> = None;
        // The frame the successful split ran under: its `updateLHSState`
        // runs under it too (`liftTCM $ updateLHSState …` inside `splitArg`
        // and `splitRest`).
        #[allow(clippy::type_complexity)]
        let mut chosen: Option<
            Result<(crate::monad::base::CallRange, Option<crate::interaction::highlighting::HlFrame>, usize), NamedArg<a::Pattern>>,
        > = None;
        for k in candidates {
            // `traceCall (CheckPattern p tel a)` (`Rules/LHS.hs:1048`): `getRange p`.
            let pr_range = agda_syntax::position::HasRange::range(&st.eqs[k].pat);
            let pr = crate::monad::base::CallRange::of(pr_range.clone());
            // Highlighted at the `Interactive` level; the call covers the
            // split and its `updateLHSState` both, which run apart here.
            let hl = crate::interaction::highlighting::hl_pre(tc, || pr_range);
            let pat_ty = crate::rules::term::dom_type(tc, st.eqs[k].dom).term;
            match try_soft(tc, |tc| crate::interaction::highlighting::hl_with_range(tc, &hl, |tc| crate::error_pretty::check_pattern_call(tc, &st.eqs[k].pat, &st.tel, pat_ty, pr.clone(), |tc| crate::rules::modality::apply_modalities_to_context(tc, mods, |tc| split_arg(tc, mf, &st, k))))) {
                Ok(s) => {
                    next = Some(s);
                    chosen = Some(Ok((pr, hl, k)));
                    break;
                }
                Err(e) => {
                    // A `NotImplemented` must not be masked by a later soft
                    // failure: it is the honest answer.
                    if matches!(e, TCErr::NotImplemented(_)) {
                        return Err(e);
                    }
                    // A soft failure is a `Left` of `splitArg`'s `ExceptT`,
                    // under the `traceCall`: the call returned.
                    crate::interaction::highlighting::hl_post(tc, &hl);
                    if first_err.is_none() {
                        first_err = Some(e);
                    }
                }
            }
        }
        // `foldr trySplit trySplitRest splitsToTry`: the rest is the *last*
        // resort, tried only once every argument split has failed.
        if next.is_none() {
            let Some(p) = st.rest.first().cloned() else {
                // Upstream's `Left [] -> __IMPOSSIBLE__` when there were no
                // splits to try, and the first split error otherwise.
                return match first_err {
                    Some(e) => Err(e),
                    None => crate::monad::base::impossible(),
                };
            };
            // `LetLHS -> __IMPOSSIBLE__` (`Rules/LHS.hs:1118`): a `let` pattern
            // has no projections.  Refused rather than `impossible()`, since
            // the claim is about the scope checker's `checkValidLetPattern`.
            let LetOrClause::ClauseLHS(f) = mf else {
                return Err(TCErr::NotImplemented(
                    "a projection pattern in a let-bound pattern (Rules/LHS.hs:1118)",
                ));
            };
            // `splitRest p = setCurrentRange p $ …` (`Rules/LHS.hs:1091`).
            match try_soft(tc, |tc| {
                at_pattern(tc, Some(&p), |tc| {
                    crate::rules::modality::apply_modalities_to_context(tc, mods, |tc| split_rest(tc, f, &st, &p))
                })
            }) {
                Ok(s) => {
                    next = Some(s);
                    chosen = Some(Err(p));
                }
                Err(e) => {
                    if matches!(e, TCErr::NotImplemented(_)) {
                        return Err(e);
                    }
                    if first_err.is_none() {
                        first_err = Some(e);
                    }
                }
            }
        }
        match next {
            Some(s) => {
                let update = |tc: &mut Tc<'_>| {
                    crate::rules::modality::apply_modalities_to_context(tc, mods, |tc| update_lhs_state(tc, s))
                };
                st = match chosen.take() {
                    Some(Ok((pr, hl, k))) => {
                        let pat_ty = crate::rules::term::dom_type(tc, st.eqs[k].dom).term;
                        let s = crate::interaction::highlighting::hl_with_range(tc, &hl, |tc| {
                            crate::error_pretty::check_pattern_call(tc, &st.eqs[k].pat, &st.tel, pat_ty, pr, update)
                        })?;
                        crate::interaction::highlighting::hl_post(tc, &hl);
                        s
                    }
                    Some(Err(p)) => at_pattern(tc, Some(&p), update)?,
                    None => update(tc)?,
                };
            }
            None => return Err(first_err.expect("some attempt failed")),
        }
    }
}

/// `splitArg`.
fn split_arg(tc: &mut Tc<'_>, mf: LetOrClause, st: &LHSState, k: usize) -> TCM<LHSState> {
    // `notRecPat` (`Rules/LHS.hs:1066-1071`): "Exit early when we are
    // checking a let-pattern and encounter a non-record pattern."
    let not_rec_pat = |tc: &mut Tc<'_>| -> TCM<()> {
        match mf {
            LetOrClause::LetLHS => crate::rules::type_error(tc, TypeError::ShouldBeRecordPattern),
            LetOrClause::ClauseLHS(_) => Ok(()),
        }
    };
    let eq = st.eqs[k].clone();
    // "in order to split, v must be a variable."
    let tel = st.tel.clone();
    let i = tc.add_context_tele(&tel, |tc| is_var(tc, eq.term))?;
    let Some(i) = i else {
        // Upstream is `isEtaVar v a`, not `isVar`: a variable of eta-record type
        // may arrive here already eta-expanded into its constructor, and
        // `isEtaVar` walks back through the projections to the variable
        // underneath.  [`is_var`] is the plain version, so this port refuses
        // where upstream would have found the variable.  That is the
        // over-rejecting direction and it is **not** where a record
        // constructor pattern is meant to land: reaching it means
        // `updateProblemEqs` declined to decompose an equation it should have
        // (see [`fully_applied_con_type`]), and the message below names the
        // symptom rather than the cause.
        //
        // Where `isEtaVar` is certainly `Nothing` too -- the refined argument
        // is a data constructor, a literal, a definition, … (`Fail/Issue3014`:
        // `true`) -- this is upstream's soft `SplitOnNonVariable v a`.
        let certain = tc.add_context_tele(&tel, |tc| {
            let v = crate::reduce::whnf(tc, eq.term)?.ignore();
            crate::rules::lhs::unify::certainly_not_eta_var(tc, v)
        })?;
        if certain.is_some() {
            return crate::rules::type_error(tc, TypeError::SplitOnNonVariable);
        }
        return crate::rules::generic_error(tc, "Cannot pattern match on a non-variable");
    };
    let n = st.tel.len();
    let pos = n
        .checked_sub(i as usize + 1)
        .ok_or(TCErr::NotImplemented("split variable outside the telescope"))?;
    let delta1 = Tele {
        entries: st.tel.entries[..pos].to_vec(),
    };
    let dom = st.tel.entries[pos].dom;
    let delta2 = Tele {
        entries: st.tel.entries[pos + 1..].to_vec(),
    };
    match strip_as(&eq.pat) {
        a::Pattern::LitP(lp) => {
            let lit = lp.literal.clone();
            // `expandLitPattern` (`TypeChecking/Patterns/Abstract.hs:33`),
            // which `checkLeftHandSide` runs over every pattern *before* it
            // splits:
            //
            // ```haskell
            // A.LitP info (LitNat n)
            //   | n < 0  -> typeError NegativeLiteralInPattern
            //   | n > 20 -> typeError LiteralTooBig
            //   | otherwise -> <the suc/zero tower>
            // ```
            //
            // This port splits on the literal directly rather than expanding
            // it, so neither guard had anywhere to fire and
            // `~/agda/test/Fail/LiteralTooBig` — `test 42 = Nat` and nothing
            // else — **exited 0**.  It was masked until this commit, because
            // the file opens `import Agda.Builtin.Nat` and that import did not
            // certify while the `COMPILE` pragma was refused.
            //
            // The two guards are ported; the expansion is not, and does not
            // need to be — what it buys upstream is that a literal and a
            // constructor pattern for the same number are the same split, and
            // `split_lit` already is that split.
            //
            // `GenericError` rather than a `TypeError` constructor, so this is
            // exit 86 where `agda` gives 42 `[LiteralTooBig]`: the shared
            // `TypeError` enum has no variant for either name and widening it
            // is not this function's to do.  Over-rejecting with upstream's own
            // prose is the honest shape.
            if let agda_syntax::literal::Literal::LitNat(n) = &lit {
                use num_bigint::BigInt;
                if *n < BigInt::from(0) {
                    return crate::rules::generic_error(
                        tc,
                        "NegativeLiteralInPattern: Negative literals are not supported in patterns",
                    );
                }
                if *n > BigInt::from(20) {
                    return crate::rules::generic_error(
                        tc,
                        "LiteralTooBig: Matching on natural number literals is done by \
                         expanding the literal to the corresponding constructor pattern, \
                         so you probably don't want to do it this way",
                    );
                }
            }
            // The expansion itself (`p <- expandLitPattern p`,
            // `Rules/LHS.hs:1062`): a `Nat` literal is split as the
            // `suc`/`zero` constructor tower it denotes, so that `f 0` and
            // `f (suc m)` are one constructor split, as upstream.  Splitting on
            // the literal directly (as this port once did) leaves a
            // literal/`otherwise` split beside a constructor split on the
            // same variable, and coverage then could not see that
            // `f {suc m} {0}` was covered by an absurd case (stdlib's
            // `Data.Nat.Properties`, `m<1+n⇒m<n∨m≡n`).
            let expanded = crate::rules::with::expand_lit_pattern(tc, strip_as(&eq.pat).clone())?;
            if let cp @ a::Pattern::ConP(c) = &expanded {
                let amb = c.name.clone();
                return split_con(tc, mf, st, &delta1, dom, &delta2, Some(&amb), false, cp);
            }
            // After `expandLitPattern`'s guards, as upstream: a `Nat` literal
            // becomes a `data` constructor there and meets `checkMatchingAllowed`,
            // any other literal meets `notRecPat`; both say `ShouldBeRecordPattern`.
            not_rec_pat(tc)?;
            split_lit(tc, st, &delta1, dom, &delta2, &lit)
        }
        a::Pattern::ConP(cp) => {
            let amb = cp.name.clone();
            let lazy = cp.info.lazy == agda_syntax::info::ConPatLazy::ConPatLazy;
            split_con(tc, mf, st, &delta1, dom, &delta2, Some(&amb), lazy, strip_as(&eq.pat))
        }
        // `p@A.RecP{} -> splitCon delta1 dom adelta2 p Nothing`: the same
        // split as a constructor pattern, with the constructor read off the
        // record type by `getRecordConstructor` instead of disambiguated from
        // a name.  A no-eta record without `pattern` and a coinductive one are
        // refused by `checkMatchingAllowed` inside, exactly as for the
        // constructor written by name.
        a::Pattern::RecP(_) => split_con(tc, mf, st, &delta1, dom, &delta2, None, false, strip_as(&eq.pat)),
        // `p@(A.EqualP _ ts) -> notRecPat $ splitPartial delta1 dom adelta2 ts`.
        a::Pattern::EqualP(p) => {
            not_rec_pat(tc)?;
            let ts = partial::equations(p);
            partial::split_partial(tc, st, &delta1, dom, &delta2, &ts)
        }
        a::Pattern::DefP(_) => Err(TCErr::NotImplemented("defined pattern (higher inductive type)")),
        // Upstream's `__IMPOSSIBLE__` (`Rules/LHS.hs:320`, `:344`, `:500`,
        // `:562`, `:987`, `:1086`).  A with-pattern is consumed by
        // `buildWithFunction`, which strips the `A.WithP` wrapper off the
        // first `n` of them and hands the *contents* to `checkFunDefS` as
        // ordinary patterns ([`crate::rules::with::build_with_function`]); any
        // that are left over are trailing and `check_clause` rejects them with
        // `UnexpectedWithPatterns` before the split loop is entered.  So this
        // arm is unreachable — and it is a refusal rather than an
        // `impossible()` because "unreachable" is an argument about a module
        // this one does not own.
        a::Pattern::WithP(_) => Err(TCErr::NotImplemented(
            "a with-pattern reached splitArg (Rules/LHS.hs's __IMPOSSIBLE__; \
             buildWithFunction should have consumed it)",
        )),
        a::Pattern::PatternSynP(_) => Err(TCErr::NotImplemented(
            "pattern synonym that survived the scope checker",
        )),
        // `needs_split` selected this equation, so nothing else can be here.
        _ => crate::monad::base::impossible(),
    }
}

/* -------------------------------------------------------------------------- */
/* splitRest: the projection (copattern) left-hand side                       */
/* -------------------------------------------------------------------------- */

/// `patternsToElims`.
///
/// ```haskell
/// patternsToElims = map toElim
///   where
///     toElim :: NamedArg DeBruijnPattern -> Elim
///     toElim (Arg ai (Named _ (ProjP o d))) = Proj o d
///     toElim (Arg ai (Named _ p))           = Apply $ Arg ai $ toTm p
/// ```
///
/// This is the one place a `ProjP` has to be read rather than skipped:
/// `self`, the partial application a copattern projects out of, is exactly the
/// defined name applied to the *elimination* form of the patterns so far, and
/// a projection pattern is an elimination.  [`unify::pattern_to_term`] cannot
/// do it — a projection has no term form and it `__IMPOSSIBLE__`s — so the
/// `ProjP` case is dispatched here, before the term conversion is reached.
pub fn patterns_to_elims(
    tc: &mut Tc<'_>,
    ps: &[NamedArg<DeBruijnPattern>],
) -> TCM<Vec<Elim>> {
    let mut out = Vec::with_capacity(ps.len());
    for p in ps {
        match &p.thing.thing {
            Pattern::ProjP(o, d) => out.push(Elim::Proj(*o, *d)),
            // `toElim (Arg ai (Named _ (IApplyP _ t u x))) = IApply t u (var $ dbPatVarIndex x)`:
            // an interval pattern eliminates a *path*, so its elimination
            // carries the endpoints `reduceIApply` reads.
            Pattern::IApplyP(_, t, u, x) => {
                let v = tc.st.terms.var(Tier::Scratch, x.index, &[]);
                out.push(Elim::IApply(*t, *u, v));
            }
            q => {
                let info = tc.st.terms.intern_arg_info(p.info.clone());
                let u = unify::pattern_to_term(tc, q)?;
                out.push(Elim::Apply(info, u));
            }
        }
    }
    Ok(out)
}

/// `copatternMatchingAllowed` at a record (`Monad/Base.hs:2818`).
///
/// ```haskell
/// instance CopatternMatchingAllowed HasEta where
///   copatternMatchingAllowed = \case
///     YesEta  -> True
///     NoEta p -> p == CopatternMatching
/// ```
///
/// Upstream's `HasEta' PatternOrCopattern` is two fields here —
/// [`RecordData::eta_equality`](crate::monad::state::RecordData::eta_equality)
/// is the `YesEta`/`NoEta` bit and
/// [`RecordData::pattern_matching`](crate::monad::state::RecordData::pattern_matching)
/// is `NoEta`'s payload, `true` for `PatternMatching`
/// (`rules/record.rs`'s `pat_copat == PatternMatching`).
fn copattern_matching_allowed(rd: &crate::monad::state::RecordData) -> bool {
    use crate::monad::state::EtaEquality;
    match rd.eta_equality {
        EtaEquality::Specified(true) | EtaEquality::Inferred(true) => true,
        _ => !rd.pattern_matching,
    }
}

/// `patternMatchingAllowed` at a record (`Syntax/Common.hs:263`).
///
/// ```haskell
/// instance PatternMatchingAllowed HasEta where
///   patternMatchingAllowed = \case
///     YesEta  -> True
///     NoEta p -> p == PatternMatching
/// ```
///
/// The dual of [`copattern_matching_allowed`], and it reads the *same two*
/// fields the other way round: `eta_equality` is the `YesEta`/`NoEta` bit and
/// `pattern_matching` is `NoEta`'s payload, `true` for `PatternMatching`.
fn pattern_matching_allowed(rd: &crate::monad::state::RecordData) -> bool {
    use crate::monad::state::EtaEquality;
    match rd.eta_equality {
        EtaEquality::Specified(true) | EtaEquality::Inferred(true) => true,
        _ => rd.pattern_matching,
    }
}

/// `checkMatchingAllowed` (`Rules/LHS.hs:1624`), the record half.
///
/// ```haskell
/// checkMatchingAllowed mf d = \case
///   IsRecord InductionAndEta { recordInduction=ind, recordEtaEquality=eta }
///     | Just CoInductive <- ind          -> typeError SplitOnCoinductive
///     | not $ patternMatchingAllowed eta -> typeError $ SplitOnNonEtaRecord d
///     | otherwise                        -> return ()
/// ```
///
/// Both used to be refusals until the goldens were measured: the three
/// `test/Fail` cases naming them (`DataRecordCoinductive`,
/// `MatchingOnCoinductiveRecord`, `Issue4560NoPatternMatchingWithoutEta`)
/// were the only census rows reaching this function's refusals.
///
/// What it must *not* do is fall through: a match on a coinductive record's
/// constructor is the one thing in this function whose absence is a soundness
/// bug rather than a message bug.
fn check_matching_allowed(tc: &mut Tc<'_>, d: QNameId) -> TCM<()> {
    let Some(def) = tc.st.def_id(d).and_then(|i| tc.st.definition(i)) else {
        return Err(TCErr::NotImplemented(
            "a record type with no Definition in the signature",
        ));
    };
    let Defn::Record(rd) = &def.the_def else {
        // The caller only reaches here on `DataOrRecord::IsRecord`, which is
        // read off this very `Defn`.
        return crate::monad::base::impossible();
    };
    if rd.induction == Some(agda_syntax::common::Induction::CoInductive) {
        return crate::rules::type_error(tc, TypeError::SplitOnCoinductive);
    }
    if !pattern_matching_allowed(rd) {
        return crate::rules::type_error(tc, TypeError::SplitOnNonEtaRecord(d));
    }
    Ok(())
}

/// `checkParameters dc d pars` (`Rules/LHS.hs:2067`).
///
/// ```haskell
/// checkParameters dc d pars = do
///   a <- reduce (Def dc [])
///   case a of
///     Def d0 es -> do
///       let vs = mustAllApplyElims es
///       t <- typeOfConst d
///       compareArgs [] [] t (Def d []) vs (take' (length vs) pars)
///     _ -> __IMPOSSIBLE__
/// ```
///
/// Issue #2374: the record type the *projection* says it belongs to and the
/// record type the *target* is must agree on their parameters.  For a plain
/// `record` declaration `Def dc []` is already in normal form with an empty
/// spine, so `vs` is empty and the comparison is vacuous; what this catches is
/// a record name that is a *module-application copy*, whose reduct carries the
/// section's arguments.
fn check_parameters(
    tc: &mut Tc<'_>,
    dc: QNameId,
    d: QNameId,
    pars: &[(crate::syntax_internal::ArgInfoId, TermId)],
) -> TCM<()> {
    let v = tc.st.terms.def(Tier::Scratch, dc, &[]);
    let a = crate::reduce::reduce(tc, v)?;
    let Term::Def(_, _) = tc.st.terms.view(a) else {
        // Upstream's `__IMPOSSIBLE__`: `dc` is a record type name, so `Def dc
        // []` reduces to a `Def`.  A refusal rather than a panic, because
        // "unreachable" here is an argument about the signature.
        return Err(TCErr::NotImplemented(
            "a record type name that does not reduce to a definition (checkParameters)",
        ));
    };
    let es: Vec<Elim> = tc.st.terms.spine(a).to_vec();
    let Some(vs) = crate::conversion::all_apply_elims(&es) else {
        return Err(TCErr::NotImplemented(
            "a record type whose reduct is projected (checkParameters)",
        ));
    };
    if vs.is_empty() {
        return Ok(());
    }
    if pars.len() < vs.len() {
        // `take' (length vs) pars` would silently shorten one side; a length
        // mismatch means the target is under-applied, which no well-formed
        // record type application is.
        return Err(TCErr::NotImplemented(
            "an under-applied record type in a projection pattern (checkParameters)",
        ));
    }
    let Some(t) = tc.st.def_id(d).and_then(|i| tc.st.definition(i)).map(|x| x.ty.get()) else {
        return crate::monad::base::impossible();
    };
    let head = tc.st.terms.def(Tier::Scratch, d, &[]);
    crate::conversion::elims::compare_args(tc, &[], &[], t, head, &vs, &pars[..vs.len()])
}

/// One candidate of `disambiguateProjection`'s `tryProj`.
///
/// Returns the *written* name `d0` (upstream returns `d0`, not the original
/// `projOrig`, so that the internal `ProjP` records what the user wrote), the
/// projection's type instantiated at the record parameters, the **field**
/// decoration's `ArgInfo` — whose modality resurrects irrelevant pattern
/// variables in [`split_rest`] — and `projArgInfo`, the `ArgInfo` of the
/// principal (record) argument, which becomes the `ProjP`'s own.
fn try_proj(
    tc: &mut Tc<'_>,
    fs: &[agda_syntax::common::Arg<QNameId>],
    r: QNameId,
    vs: &[(crate::syntax_internal::ArgInfoId, TermId)],
    h: Option<agda_syntax::common::Hiding>,
    d0: QNameId,
    constraints_ok: bool,
) -> TCM<(QNameId, Type, ArgInfo, ArgInfo)> {
    // `wrongProj Nothing d` (`Rules/LHS.hs:1814`), upstream's own verdict that
    // this candidate cannot eliminate the target.
    //
    // # All five of upstream's `wrongProj` arms are named
    //
    // Four of them turn on *is `d0` a proper projection at all*, and this port
    // used to refuse them, because `monad/signature.rs`'s `copy_def` did not
    // take upstream's `size ts' == n`/`isVar0` disjunct (issue #1413): a
    // projection copied by `open R {{...}}` came out of the signature as an
    // ordinary function, so "not a projection" here was this port's mistake as
    // often as the user's.  Measured then over `test/Fail`: six cases on the
    // `funProjection = Left` arm, one golden in six agreeing.
    //
    // `copy_def_` now computes upstream's `proj` whole, so the signature's
    // `funProjection` is upstream's for every copy, and the other producer
    // (`rules::record::check_record_projections`) writes `Right` exactly where
    // upstream does.  `makeProjection` (`crate::projection_like`) produces
    // `projProper = Nothing`, which upstream also sends to `wrongProj` (the
    // `qr <- maybe (wrongProj Nothing d)` line below).
    //
    // A wrong verdict here could only matter in the zero-hit case: one
    // successful candidate is taken whatever the others failed with (see the
    // caller's `1 =>` arm), so this changes which error is reported, never
    // whether a candidate is chosen.
    fn wrong_proj(tc: &mut Tc<'_>, d: QNameId) -> TCM<(QNameId, Type, ArgInfo, ArgInfo)> {
        crate::rules::type_error(tc, TypeError::CannotEliminateWithProjection(None, d))
    }
    // `isProjection d0`.
    let (dty, proj) = {
        // Upstream's `isProjection` starts from `getConstInfo`, so a name with
        // no `Definition` at all is not a rejected candidate but a signature
        // this build did not populate — an unelaborated import cone, typically.
        let Some(def) = tc.st.def_id(d0).and_then(|i| tc.st.definition(i)) else {
            return Err(TCErr::NotImplemented(
                "a projection candidate with no Definition in the signature",
            ));
        };
        // `Nothing -> wrongProj Nothing d0`: not a `Function`, or a `Function`
        // whose `funProjection` is `Left`.
        let Defn::Function(fd) = &def.the_def else {
            return wrong_proj(tc, d0);
        };
        let Some(p) = fd.projection.clone() else {
            return wrong_proj(tc, d0);
        };
        (def.ty.get(), p)
    };
    // `qr <- maybe (wrongProj Nothing d) return $ projProper proj` and
    // `let d = projOrig proj`.  This port folds both into `Projection::orig`:
    // `Some` *is* `projProper = Just{}`, and the record type `projProper`
    // carries is `Projection::from_type` (see `monad/signature.rs`'s
    // `childToParent`, which reads it that way).
    //
    // `projProper = Nothing` (a projection-like function, made by
    // `crate::projection_like::make_projection`): `wrongProj Nothing d` with
    // `d = projOrig`, which is [`Projection::like_orig`].
    let Some(d) = proj.orig else {
        let Some(d) = proj.like_orig else {
            return Err(TCErr::NotImplemented(
                "a projection-like candidate in a projection pattern with no \
                 recorded projOrig",
            ));
        };
        return wrong_proj(tc, d);
    };
    let qr = proj.from_type;
    // "If projIndex==0, then the projection is already applied to the record
    // value (like in `open R r`), and then it is no longer a projection but a
    // record field": `when (null $ projLams proj) $ wrongProj Nothing d`.
    //
    // The signature never holds index 0 — `copy_def_`'s `isVar0` index is
    // raised by `add_constant`'s `abstract tel'` with `size tel >= 1` — so
    // this is the guard upstream writes rather than one anything trips.
    if proj.index == 0 {
        return wrong_proj(tc, d);
    }
    // **The check that makes a copattern sound**, and the one `wrongProj` arm
    // this port names.  `d` must be a field of the record type the target
    // actually has; otherwise this is a projection of some *other* record and
    // the clause would define a field the definition does not have.
    // `argd <- List.find ((d ==) . unDom) fs`.
    //
    // Unlike the four above it, this arm does not ask whether `d` is a
    // projection — it already is one — but whether it belongs to *this*
    // record, which is a comparison of two `QNameId`s against a list the
    // signature stores verbatim.  `test/Fail/Issue950` is the census's witness
    // and its golden is `[CannotEliminateWithProjection]`;
    // `scripts/copattern-oracle.sh`'s `RejWrongRecord` is the synthetic one.
    let Some(argd) = fs.iter().find(|a| a.thing == d) else {
        return crate::rules::type_error(tc, TypeError::CannotEliminateWithProjection(None, d0));
    };
    // Issue #4998: the `ArgInfo` for the clause right-hand side comes from the
    // *field decoration*, not from the principal argument.
    let field_info = argd.info.clone();
    // `projArgInfo proj = getArgInfo $ last $ getProjLams lams`.  Recovered
    // from the type for the reason `rules/application.rs`'s `proj_arg_info`
    // gives: `projLams` is by construction the first `projIndex` domains of
    // the definition's own type.
    let (lams, _) =
        crate::telescope::tele_view_up_to(&mut tc.st.terms, proj.index as usize, dty);
    // Not `wrong`: upstream writes `last $ getProjLams lams`, a partial
    // function it never guards, because `projIndex >= 1` was just checked.
    // An empty telescope here is a signature that disagrees with itself, not
    // a candidate the user got wrong.
    let Some(e) = lams.entries.last() else {
        return Err(TCErr::NotImplemented(
            "a projection whose projLams telescope is empty despite projIndex >= 1",
        ));
    };
    let princ_info = tc.st.terms.arg_info(tc.st.terms.dom(e.dom).info).clone();
    // Issue #2374/#3289: a prefix projection can also be disambiguated by its
    // hiding; a postfix one carries none, hence the `Option`.
    if let Some(h) = h {
        if !same_hiding(&h, &princ_info) {
            // `softTypeError $ WrongHidingInProjection d` (`Rules/LHS.hs:1866`),
            // upstream's sole raise site for the constructor.  Note it is `d`,
            // the *original* projection, not the written `d0`.
            return crate::rules::type_error(tc, TypeError::WrongHidingInProjection(d));
        }
    }
    // Issue #1976: check the parameters.  Inside `tryProj`, so that a
    // candidate this rejects is discarded rather than failing the whole
    // disambiguation.
    //
    // ```haskell
    // mst <- suspendErrors $
    //   if constraintsOk then Just . snd <$> localTCStateSaving chk
    //   else Nothing <$ nonConstraining chk
    // ```
    //
    // The state saving of the second pass is the caller's (it rolls every
    // candidate back and re-runs the one it picks).
    if constraints_ok {
        check_parameters(tc, qr, r, vs)?;
    } else {
        crate::constraints::non_constraining(tc, |tc| check_parameters(tc, qr, r, vs))?;
    }
    // `dType <- defType <$> getConstInfo d  -- full type!`: the *original*
    // projection's type, not the written `d0`'s.  `vs` are the parameters of
    // the record type the original projects from; a copy's type has its
    // module's arguments already applied and would be over-applied by them.
    let _ = dty;
    let Some(dty) = tc.st.def_id(d).and_then(|i| tc.st.definition(i)).map(|x| x.ty.get()) else {
        return Err(TCErr::NotImplemented(
            "the original of a projection candidate has no Definition in the signature",
        ));
    };
    let args: Vec<TermId> = vs.iter().map(|(_, t)| *t).collect();
    let pty = crate::telescope::pi_apply_m(tc, dty, &args)?;
    // Not `wrong`: upstream's `dType `piApplyM` vs` is unguarded and
    // `__IMPOSSIBLE__`s rather than rejecting, so a `None` is this port's
    // telescope disagreeing with the signature, not the user's mistake.
    let Some(pty) = pty else {
        return Err(TCErr::NotImplemented(
            "a projection type that does not apply to the record parameters",
        ));
    };
    Ok((d0, pty, field_info, princ_info))
}

/// `liftTCM $ storeDisambiguatedProjection d` (`Rules/LHS.hs:1808`), for
/// the occurrence of `amb` that names `d`.
fn store_projection_occurrence(tc: &mut Tc<'_>, amb: &a::name::AmbiguousQName, d: QNameId) {
    let q = amb.get_ambiguous().into_iter().find(|q| tc.st.terms.intern_qname(q.clone()) == d);
    if let Some(q) = q {
        crate::interaction::highlighting::store_disambiguated_projection(tc, &q);
    }
}

/// `disambiguateProjection h ambD b` (`Rules/LHS.hs:1770`).
///
/// Both of upstream's passes are ported: first forbidding new constraints
/// (`nonConstraining` around `checkParameters`), taking the head of any
/// survivors (the guard `constraintsOk <= null disambs` is vacuous for
/// `False`); then allowing them but insisting the survivor be unique, with
/// `AmbiguousProjection` if two remain.
///
/// # Where this refuses rather than follows
///
/// * First-pass survivors that disagree on the principal argument's
///   `ArgInfo`: upstream's head-of-list pick is then order-dependent in a way
///   that reaches the `ProjP`.  (Survivors always share the original field,
///   hence its type and decoration; the written name is normalised by
///   `getOriginalProjection` wherever it is matched.)
/// * A candidate dropped by one of this port's own gaps (`NotImplemented`)
///   when the verdict could depend on it: it might have been the head, a
///   second survivor, or the unique one.
fn disambiguate_projection(
    tc: &mut Tc<'_>,
    h: Option<agda_syntax::common::Hiding>,
    amb: &a::name::AmbiguousQName,
    b: Type,
) -> TCM<(QNameId, bool, QNameId, Type, ArgInfo, ArgInfo)> {
    // `tryRecordType (unArg b)`.  "It could be a meta, but since we cannot
    // postpone lhs checking, we crash here."
    // `notRecord blk = wrongProj (Just (getBlocker blk)) $ List1.head ds`, so
    // the `QName` upstream reports is the *first* name of the ambiguous group,
    // not a candidate that failed.
    let not_record = |tc: &mut Tc<'_>| -> TCM<(QNameId, bool, QNameId, Type, ArgInfo, ArgInfo)> {
        let d = tc.st.terms.intern_qname(amb.head_amb_q().clone());
        crate::rules::type_error(tc, TypeError::CannotEliminateWithProjection(None, d))
    };
    let bb = crate::reduce::whnf(tc, b.term)?;
    // A **blocked** target: `notRecord blk = wrongProj (Just (getBlocker
    // blk))`, i.e. `CannotEliminateWithProjection` carrying the blocker.
    // `wrongProj` is a `softTypeError`, and
    // `catchIlltypedPatternBlockedOnMeta` (`Rules/Term.hs:1032`) reads the
    // blocker back: the function definition or pattern lambda being checked
    // is postponed on it (`rules::term::catch_illtyped_pattern_blocked_on_meta`).
    // What the user sees when the meta is never solved is the enclosing
    // `[UnsolvedConstraints]` (`test/Fail/Issue950b`: `f : ?`, `x f = ?`);
    // `test/Succeed/Issue2288b` is a program `agda` accepts that reaches here
    // the same way.
    if let crate::syntax_internal::Blocked::Blocked(blk, _) = &bb {
        let d = tc.st.terms.intern_qname(amb.head_amb_q().clone());
        return crate::rules::type_error(
            tc,
            TypeError::CannotEliminateWithProjection(Some(blk.clone()), d),
        );
    }
    let head = bb.ignore();
    let Term::Def(r, _) = tc.st.terms.view(head) else {
        // `notRecord` is named only on a head that is *positively* not a record
        // type — a sort, or a function type with a **visible** domain.  Those
        // are the three `test/Fail` witnesses (`Issue2332` and `Issue2928`
        // eliminate a `Set → …`, `CopatternsSplitErrorWithUnboundDBIndex` an
        // `A → A → A × A`), and their goldens are
        // `[CannotEliminateWithProjection]`.  Probed: all three arrive with
        // `hiding = NotHidden`.
        //
        // A **hidden or instance** domain is not that.  Upstream's `checkLHS`
        // inserts the implicit and instance arguments before it ever splits on
        // a projection, so it never *sees* such a `Pi` here; this port does not
        // insert them when the next pattern is a projection, and the leftover
        // `Pi` is that gap.  `test/Succeed/Issue2288b` is the witness — a
        // program `agda` **accepts** whose target at this point is
        // `{{_ : Functor M}} → Functor (StateT S M)`, probed as
        // `hiding = Instance(NoOverlap)`, with the projection `.fmap` that
        // upstream resolves against the record underneath.
        //
        // Anything else reaching here — a `Lam`, a `Con`, a `Var`, a `Dummy` —
        // is likewise a whnf this port produced where upstream would have had a
        // `Def`.  A positive test, not a negative one: the cost of being wrong
        // in this direction is a confident tag on a port gap.
        return match tc.st.terms.view(head) {
            Term::Sort(_) => not_record(tc),
            Term::Pi(d, _) => {
                let d = *tc.st.terms.dom(d);
                let dom_hiding = tc.st.terms.arg_info(d.info).hiding;
                if !matches!(dom_hiding, agda_syntax::common::Hiding::NotHidden) {
                    Err(TCErr::NotImplemented(
                        "a projection against a function type with a hidden or \
                         instance domain: upstream inserts those arguments \
                         before splitting on a projection and this port does \
                         not, so the function type is this port's and not the \
                         user's",
                    ))
                } else {
                    not_record(tc)
                }
            }
            _ => Err(TCErr::NotImplemented(
                "a projection whose target reduces to neither a Def, a function \
                 type nor a sort",
            )),
        };
    };
    let es: Vec<Elim> = tc.st.terms.spine(head).to_vec();
    let Some(vs) = crate::conversion::all_apply_elims(&es) else {
        return not_record(tc);
    };
    let rd = match tc.st.def_id(r).and_then(|i| crate::opacity::visible_def(tc.st, &tc.env, i)) {
        Some(def) => match &def.the_def {
            Defn::Record(rd) => (**rd).clone(),
            // A `Def` that is not a record: upstream's `tryRecordType` returns
            // `Left` and this is `notRecord` proper.
            _ => return not_record(tc),
        },
        // No `Definition` at all.  Upstream reaches `tryRecordType` through
        // `getConstInfo`, which cannot return nothing, so this is a signature
        // this build did not populate rather than a non-record target — the
        // same distinction `try_proj` draws above.
        None => {
            return Err(TCErr::NotImplemented(
                "a projection target whose head has no Definition in the signature",
            ))
        }
    };
    // `comatching = ind == Just CoInductive || copatternMatchingAllowed eta`.
    let comatching = rd.induction == Some(agda_syntax::common::Induction::CoInductive)
        || copattern_matching_allowed(&rd);
    let fs: Vec<agda_syntax::common::Arg<QNameId>> = rd.fields.to_vec();

    let cands: Vec<QNameId> = {
        let mut v: Vec<QNameId> = Vec::new();
        for q in amb.get_ambiguous().iter() {
            let d0 = tc.st.terms.intern_qname(q.clone());
            if !v.contains(&d0) {
                v.push(d0);
            }
        }
        v
    };

    // First pass: `tryDisambiguate False`, "a disambiguation that doesn't
    // produce any new constraints" (`nonConstraining` around
    // `checkParameters`).  Any survivor at all is taken: the guard
    // `constraintsOk <= null disambs` is vacuous for `False`, so upstream
    // commits to the *head* of the survivors.  Which head is order-dependent,
    // but every survivor projects with the same original field (`argd` is a
    // field of `r`, and a record's fields have distinct names), so its
    // projected type and field decoration are the same; the written name
    // `d0` is normalised by `getOriginalProjection` wherever a projection
    // pattern is matched.  What can still differ is the principal argument's
    // `ArgInfo` (a copy made by `open R {{...}}` has an instance one), which
    // the `ProjP` keeps: survivors that disagree on it are refused rather
    // than ordered.
    let mut pass1: Vec<(QNameId, Type, ArgInfo, ArgInfo)> = Vec::new();
    let mut any_unported: Option<TCErr> = None;
    for &d0 in &cands {
        match try_soft(tc, |tc| try_proj(tc, &fs, r, &vs, h, d0, false)) {
            Ok(hit) => pass1.push(hit),
            Err(e @ TCErr::PatternErr(_)) => return Err(e),
            Err(e) => {
                if matches!(e, TCErr::NotImplemented(_)) && any_unported.is_none() {
                    any_unported = Some(e);
                }
            }
        }
    }
    if let Some((d0, pty, fi, pi_)) = pass1.first().cloned() {
        // Compared up to `Origin`.  A copy made by `open R r` with `r` the
        // last module parameter is still a projection (`copy_def_`'s
        // `isVar0` disjunct, issue #1413), and its principal argument is that
        // module parameter (`UserWritten`), where the record's own
        // projection has `RecordSelf`: `open Category C` followed by
        // `open Category` and `F .ob = …`
        // (`Cubical.Categories.Instances.Quotient`).  The origin of a
        // `ProjP`'s argument decides no check (hiding and modality do, and
        // reflection quotes only those), so whichever head upstream takes
        // gives the same clause.
        let same_but_origin = |p: &ArgInfo| {
            let mut q = p.clone();
            q.origin = pi_.origin.clone();
            q == pi_
        };
        if pass1.iter().any(|(_, _, _, p)| !same_but_origin(p)) {
            return Err(TCErr::NotImplemented(
                "a projection pattern whose candidates survive the first pass with \
                 different principal-argument ArgInfos (upstream takes the first in \
                 scope order, which this port does not vouch for)",
            ));
        }
        // A candidate this port could not judge might have been the head.
        if let Some(e) = any_unported {
            return Err(e);
        }
        store_projection_occurrence(tc, amb, d0);
        return Ok((d0, comatching, r, pty, fi, pi_));
    }

    // Second pass: `tryDisambiguate True`, constraints allowed, but the
    // survivor must be unique.  Upstream runs each candidate under
    // `localTCStateSaving` and re-installs only the winner's state; here
    // every candidate is rolled back and the winner is re-run, which is the
    // same state because the run is deterministic.
    let mut hits: Vec<QNameId> = Vec::new();
    let mut first_err: Option<TCErr> = None;
    let mut any_unported: Option<TCErr> = None;
    for &d0 in &cands {
        let mark = tc.st.undo_mark();
        let res = try_proj(tc, &fs, r, &vs, h, d0, true);
        tc.st.rollback(mark);
        match res {
            Ok(hit) => hits.push(hit.0),
            Err(e @ TCErr::PatternErr(_)) => return Err(e),
            Err(e) => {
                if matches!(e, TCErr::NotImplemented(_)) && any_unported.is_none() {
                    any_unported = Some(e);
                } else if first_err.is_none() {
                    first_err = Some(e);
                }
            }
        }
    }
    match hits.len() {
        1 => {
            // A candidate dropped by a gap of this port might have been a
            // second survivor, which would make this an ambiguity.
            if let Some(e) = any_unported {
                return Err(e);
            }
            let d0 = hits[0];
            let (d0, pty, fi, pi_) = try_soft(tc, |tc| try_proj(tc, &fs, r, &vs, h, d0, true))?;
            store_projection_occurrence(tc, amb, d0);
            Ok((d0, comatching, r, pty, fi, pi_))
        }
        // No candidate applied.  Upstream reports the *first* collected error,
        // and so did this port — but that is only honest if every candidate
        // failed for a reason upstream would also have rejected it for.  If any
        // one of them was dropped by a gap in this port, the surviving message
        // belongs to a *different* candidate and naming it is a confident wrong
        // answer: `test/Succeed/Issue2374` is the witness, a program `agda`
        // accepts where the real candidate is lost to `copy_def`'s missing
        // `isVar0` disjunct and the leftover error is
        // `WrongHidingInProjection` from the candidate the user did not mean.
        // So an unported discard outranks a real one here.
        0 => Err(any_unported.or(first_err).unwrap_or({
            TCErr::NotImplemented("a projection pattern with no candidates at all")
        })),
        // `(_, (d,_) : (d1,_) : disambs) -> typeError $ AmbiguousProjection d …`.
        _ => {
            if let Some(e) = any_unported {
                return Err(e);
            }
            crate::rules::type_error(tc, TypeError::AmbiguousProjection(hits[0]))
        }
    }
}

/// `inverseApplyModalityButNotQuantity m` over a telescope: "update the
/// modalities of telescope variables, resurrecting irrelevant variables in
/// case of an irrelevant copattern".
///
/// The dual of [`compose_modality_onto`], and the reason it is a *division*:
/// under an irrelevant field, a variable that was unusable becomes usable,
/// because everything the right-hand side produces is itself irrelevant.
/// For a relevant field — every ordinary copattern — `m` is the unit and this
/// is the identity, which the `id != d.info` guard makes free.
fn divide_modality_onto(tc: &mut Tc<'_>, m: &agda_syntax::common::Modality, tel: &Telescope) -> Telescope {
    let mut out = tel.clone();
    for e in out.entries.iter_mut() {
        let d = *tc.st.terms.dom(e.dom);
        let mut info = tc.st.terms.arg_info(d.info).clone();
        agda_syntax::common::inverse_apply_modality_but_not_quantity(m, &mut info.modality);
        let id = tc.st.terms.intern_arg_info(info);
        if id != d.info {
            let d2 = crate::syntax_internal::Dom { info: id, ..d };
            e.dom = tc.st.terms.alloc_dom(Tier::Scratch, d2);
        }
    }
    out
}

/// `splitRest` (`Rules/LHS.hs:1089`): eliminate the *target* with a projection
/// copattern.
///
/// ```haskell
/// splitRest p = setCurrentRange p $ do
///   (orig, ambProjName) <- ifJust (A.isProjP p) return $ addContext tel $ do
///     block <- isBlocked target
///     softTypeError $ CannotEliminateWithPattern block p (unArg target)
///   (projName, comatchingAllowed, recName, projType, ai) <- suspendErrors $ do
///     let h = if orig == ProjPostfix then Nothing else Just $ getHiding p
///     addContext tel $ disambiguateProjection h ambProjName target
///   unless comatchingAllowed $ hardTypeError $ ComatchingDisabledForRecord recName
///   let self = Def f $ patternsToElims ip
///   target' <- traverse (`piApplyM` self) projType
///   let projP    = applyWhen (orig == ProjPostfix) (setHiding NotHidden) $
///                    Arg ai $ Named Nothing (ProjP orig projName)
///       ip'      = ip ++! [projP]
///       problem' = over problemRestPats (drop 1) problem
///       m        = getModality target'
///       tel'     = over listTel (map' $ inverseApplyModalityButNotQuantity m) tel
///   liftTCM $ updateLHSState (LHSState tel' ip' problem' target' psplit ixsplit prio)
/// ```
///
/// # This is a coverage *obligation*, not a coverage *decision*
///
/// Accepting one projection here says nothing about whether the definition
/// defines all of the record's fields.  That question is
/// `Coverage.hs`'s `splitResultRecord`, which is ported in
/// [`crate::coverage`] and which enumerates every field of the record as a
/// branch to be covered.  An incomplete set of copatterns therefore comes back
/// [`Coverage::Incomplete`](crate::coverage::Coverage::Incomplete) and is
/// `[CoverageIssue]`, exit 42 — the same route a missing constructor case
/// takes.  Nothing in this function may be read as "the definition is
/// complete".
///
/// # Deviation: `updateLHSState` is the loop's job
///
/// Upstream's `splitRest` ends by calling `updateLHSState` itself, as its
/// `splitCon`/`splitLit` siblings do.  In this port none of the three does:
/// [`check_lhs`] calls [`update_lhs_state`] on whatever a split returns, which
/// is the same composition with one copy of the call.
fn split_rest(
    tc: &mut Tc<'_>,
    f: QNameId,
    st: &LHSState,
    p: &NamedArg<a::Pattern>,
) -> TCM<LHSState> {
    use agda_syntax::common::{Hiding, LensHiding, ProjOrigin};
    // `A.isProjP p` on the *`NamedArg`*, whose `Arg` instance
    // (`Syntax/Abstract/Name.hs:241`) is not a pass-through:
    //
    // ```haskell
    // instance IsProjP a => IsProjP (Arg a) where
    //   isProjP p = case isProjP $ unArg p of
    //     Just (ProjPostfix , f)
    //      | getHiding p /= NotHidden -> Nothing
    //     x -> x
    // ```
    //
    // Issue #3289: `f ⦃ .x ⦄ = 0` is *not* a projection pattern.  Reading
    // the pattern without its `Arg` accepted it — measured, `Fail/Issue3289`
    // exited 0 once `open R {{...}}` copies became projections again.
    let proj_p = match p.thing.thing.is_proj_p() {
        Some((ProjOrigin::ProjPostfix, _)) if p.get_hiding() != Hiding::NotHidden => None,
        x => x,
    };
    let Some((orig, amb)) = proj_p else {
        // `softTypeError $ CannotEliminateWithPattern block p (unArg target)`
        // (`Rules/LHS.hs:1104`), upstream's sole raise site for the
        // constructor.  The blocker is not computed: upstream's is
        // `isBlocked target`, and this port drops it along with the pattern
        // and the type because nothing renders them.
        //
        // # Not when the target is a path type
        //
        // Getting *here* means [`update_problem_rest`] could not move `p` into
        // the problem, and [`pi_view`] is why: it stops at the first non-`Pi`,
        // where upstream's `updateProblemRest` uses
        // **`telViewUpToPathBoundary'`**, which reads `PathP A x y` as
        // `(i : I) → A i` and keeps going.  So on a path-typed target this
        // port has leftover patterns exactly where upstream has none, and the
        // rejection is [`pi_view`]'s, not the user's.
        //
        // Measured, not assumed: a first-blocker census over both corpora put
        // ten `test/Fail` and seven `test/Succeed` cases on this raise site.
        // **Every one of the six `Fail` cases whose golden is not
        // `[CannotEliminateWithPattern]` is `--cubical` with a path target**
        // (`ExpectedIntervalLiteral`, `Issue6757`, `Issue7803`, `Issue7811`,
        // `Issue8587`, `PathWithBoundary`), as are six of the seven `Succeed`
        // cases; and all four whose golden *is*
        // `[CannotEliminateWithPattern]` are non-cubical.  The guard separates
        // them exactly.
        let red = tc.add_context_tele(&st.tel, |tc| crate::reduce::whnf(tc, st.target.term))?;
        // # Not when the target is blocked
        //
        // Upstream's error carries `block <- isBlocked target`, and
        // `catchIlltypedPatternBlockedOnMeta` (`Rules/Term.hs:1031`) catches a
        // `CannotEliminateWithPattern` whose blocker is `Just b`: `checkFunDef`
        // then postpones the whole definition as a `CheckFunDef` constraint
        // (`Rules/Def.hs:130`) and re-checks it once the meta is solved.
        // `Cubical.Foundations.GroupoidLaws`' `lemma₁₀-back' : _` is checked
        // that way.  This port has no `CheckFunDef` solver, so the error is
        // not a verdict here.
        if let crate::syntax_internal::Blocked::Blocked(b, _) = &red {
            // Raised as the one blocked split error this port's
            // `catch_illtyped_pattern_blocked_on_meta` recognises, carrying
            // `isBlocked target`'s blocker; `rules::def::check_fun_def` then
            // postpones the definition (`CheckFunDef`).  Uncaught, it is not a
            // vetted tag and exits 86.
            let t = tc.st.terms.promote_ty(st.target);
            return crate::rules::type_error(
                tc,
                TypeError::SplitError(crate::monad::base::SplitError::BlockedType(b.clone(), t)),
            );
        }
        let is_path = {
            let t = Type {
                sort: st.target.sort,
                term: red.ignore(),
            };
            crate::monad::builtin::path_view(tc, t).is_path_type()
        };
        if is_path {
            return Err(TCErr::NotImplemented(
                "leftover patterns against a path-typed target: this port's \
                 pi_view stops at the path where upstream's \
                 telViewUpToPathBoundary' absorbs its interval argument",
            ));
        }
        // # Not once a projection has already been taken
        //
        // The other way to be here with a leftover pattern is for the target
        // to be *wrong*, and after a projection it is computed rather than
        // written: [`split_rest`] below sets `target' = projType piApplyM
        // self`, so it is only as good as the `Projection` the signature
        // stores — which is exactly what `monad::signature::copy_def` is known
        // to get wrong (it drops upstream's `isVar0` disjunct, issue #1413).
        // Before any projection the target is the user's own declared type,
        // unmediated.
        //
        // Measured, not assumed.  Probing this raise site over both corpora:
        // all four `test/Fail` cases whose golden is
        // `[CannotEliminateWithPattern]` and that reach here arrive with
        // **`projs = 0`** (`Issue3130ParenthesizedProjectionPattern`,
        // `Issue7722`, `RepeatedVariableInPattern`, `TooManyArgumentsInLHS`),
        // and `test/Succeed/Issue2296b` — a program `agda` **accepts** — is
        // the one non-`--cubical` case that arrives with `projs = 1`: its
        // `R` comes from `open M a`, a `copy_def` copy, and the target after
        // `.f` comes out as `E` where it should be `D → E`, so the leftover
        // `d` is this port's arithmetic and not the user's mistake.
        let taken_a_projection = st
            .ip
            .iter()
            .any(|a| matches!(a.thing.thing, Pattern::ProjP(..)));
        if taken_a_projection {
            return Err(TCErr::NotImplemented(
                "leftover patterns against a target computed by a previous \
                 projection split: the target is only as good as the \
                 signature's Projection, which monad::signature::copy_def does \
                 not build correctly (issue #1413)",
            ));
        }
        return crate::rules::type_error(tc, TypeError::CannotEliminateWithPattern);
    };
    // Issue #3289: postfix projections do not have hiding information for
    // their principal argument; we do not parse `{r}.p` and the like.
    let h = if orig == ProjOrigin::ProjPostfix {
        None
    } else {
        Some(p.get_hiding())
    };
    let tel = st.tel.clone();
    let target = st.target;
    let (proj_name, comatching, rec_name, proj_type, field_info, princ_info) =
        tc.add_context_tele(&tel, |tc| disambiguate_projection(tc, h, &amb, target))?;

    // `unless comatchingAllowed $ hardTypeError $ ComatchingDisabledForRecord recName`.
    //
    // Upstream's `hardTypeError` escapes the surrounding `ExceptT`, so this
    // error is never replaced by an earlier split's.  Here it travels back
    // through [`check_lhs`]'s error accumulator like any other, so a clause
    // that also had a failed *argument* split reports that one instead.  Both
    // reject; only the wording differs.
    if !comatching {
        return crate::rules::type_error(
            tc,
            TypeError::ComatchingDisabledForRecord(rec_name),
        );
    }

    // `let self = Def f $ patternsToElims ip` and
    // `target' <- traverse (`piApplyM` self) projType`.
    let ip = st.ip.clone();
    // Upstream's `ip` starts with the module parameters, because it flattens
    // the ambient Γ into the problem; here Γ stays ambient (see
    // `check_left_hand_side`), so `self` gets `freeVarsToApply f` in front of
    // the patterns — raised past the pattern telescope.  Without them `self`
    // is `f` applied to too few arguments, and a later copattern clause whose
    // type mentions an earlier one (`pathToisEquiv .equiv-proof y .fst .snd`
    // in `Agda.Builtin.Cubical.Equiv`, inside `module _ (P : …)`) does not
    // reduce through it.  Also `Succeed/Issue906EtAl`'s `Issue4418` module and
    // `Succeed/Issue1366a`, `Issue1366b` (a `where` function).
    let qn = tc.st.terms.qname(f).clone();
    let vs = crate::rules::decl::free_vars_to_apply(tc, &qn)?;
    let n_tel = tel.len() as u32;
    let target2 = tc.add_context_tele(&tel, |tc| {
        let mut es: Vec<Elim> = Vec::with_capacity(vs.len() + ip.len());
        let up = crate::substitute::raise_s(&mut tc.st.terms, n_tel);
        for e in &vs {
            es.push(crate::substitute::apply_subst_elim(
                &mut tc.st.terms,
                Tier::Scratch,
                up,
                *e,
            ));
        }
        es.extend(patterns_to_elims(tc, &ip)?);
        let self_ = tc.st.terms.def(Tier::Scratch, f, &es);
        crate::telescope::pi_apply_m(tc, proj_type, &[self_])
    })?;
    let Some(target2) = target2 else {
        // `piApplyM` on a projection type that is not a function type.  The
        // signature promised `projIndex >= 1`, so this is a signature that
        // disagrees with itself rather than a user error.
        return Err(TCErr::NotImplemented(
            "a projection whose type is not a function type",
        ));
    };

    let mut ai = princ_info;
    if orig == ProjOrigin::ProjPostfix {
        ai.set_hiding(Hiding::NotHidden);
    }
    let mut ip2 = ip;
    ip2.push(agda_syntax::common::Arg::new(
        ai,
        unnamed(Pattern::ProjP(orig, proj_name)),
    ));

    let tel2 = divide_modality_onto(tc, &field_info.modality, &st.tel);

    Ok(LHSState {
        tel: tel2,
        ip: ip2,
        eqs: st.eqs.clone(),
        rest: st.rest[1..].to_vec(),
        target: target2,
        // `Arg ai projType`: the field's decoration.
        target_mod: field_info.modality.clone(),
        psplit: st.psplit.clone(),
        prio: st.prio,
    })
}

/// `mapModality (composeModality m)` over a telescope.
fn compose_modality_onto(tc: &mut Tc<'_>, outer: &ArgInfo, tel: &Telescope) -> Telescope {
    let mut out = tel.clone();
    for e in out.entries.iter_mut() {
        let d = *tc.st.terms.dom(e.dom);
        let mut info = tc.st.terms.arg_info(d.info).clone();
        info.modality =
            agda_syntax::common::compose_modality(&outer.modality, &info.modality);
        let id = tc.st.terms.intern_arg_info(info);
        if id != d.info {
            let d2 = crate::syntax_internal::Dom { info: id, ..d };
            e.dom = tc.st.terms.alloc_dom(Tier::Scratch, d2);
        }
    }
    out
}

/// `isEtaVar`, without the eta: is this term a bare variable?
///
/// **Divergence.** Upstream eta-expands a record-typed term to find a variable
/// underneath.  Without `Rules/Record.hs` that is not available, so a split on
/// a record-typed position that upstream would allow is refused here.
fn is_var(tc: &mut Tc<'_>, v: TermId) -> TCM<Option<u32>> {
    let b = crate::reduce::whnf(tc, v)?;
    let head = b.ignore();
    match tc.st.terms.view(head) {
        Term::Var(i, es) => {
            let es = tc.st.terms.elims(Tier::of(head.raw()), es);
            if es.is_empty() {
                Ok(Some(i))
            } else {
                Ok(None)
            }
        }
        _ => Ok(None),
    }
}

/// Assemble the post-split state from `rho3 : Δ' ⊢ Δ₁(x:A)` and the new prefix.
fn rebuild(
    tc: &mut Tc<'_>,
    st: &LHSState,
    prefix: Telescope,
    delta2: &Telescope,
    rho3: PatSubst,
) -> TCM<LHSState> {
    let delta2n = delta2.len() as u32;
    let delta2p = rho3.apply_tele(tc, delta2)?;
    let mut tel = prefix;
    tel.entries.extend(delta2p.entries.iter().copied());
    let rho = PatSubst::lift(delta2n, rho3);

    let mut ip = Vec::with_capacity(st.ip.len());
    for q in st.ip.clone() {
        ip.push(map_named_arg(tc, q, |tc, q| {
            unify::apply_pat_subst_pattern(tc, &rho, q)
        })?);
    }
    let target = rho.apply_type(tc, st.target)?;
    let mut eqs = Vec::with_capacity(st.eqs.len());
    for e in st.eqs.clone() {
        eqs.push(apply_pat_subst_eq(tc, &rho, e)?);
    }
    Ok(LHSState {
        tel,
        ip,
        eqs,
        rest: st.rest.clone(),
        target,
        target_mod: st.target_mod.clone(),
        psplit: st.psplit.clone(),
        prio: st.prio,
    })
}

/// `splitLit`.
fn split_lit(
    tc: &mut Tc<'_>,
    st: &LHSState,
    delta1: &Telescope,
    dom: DomId,
    delta2: &Telescope,
    lit: &agda_syntax::literal::Literal,
) -> TCM<LHSState> {
    let info = tc.st.terms.arg_info(tc.st.terms.dom(dom).info).clone();
    if !agda_syntax::common::usable_relevance(&info) {
        // `Rules/LHS.hs:1310`/`:1363`: `unless (usableRelevance info) $
        // addContext delta1 $ softTypeError $ SplitOnIrrelevant dom`.
        return crate::rules::type_error(tc, TypeError::SplitOnIrrelevant);
    }
    let a = crate::rules::term::dom_type(tc, dom);
    // "check that a is indeed the type of lit (otherwise fail softly)"
    let d1 = delta1.clone();
    let l = lit.clone();
    tc.add_context_tele(&d1, |tc| {
        let lt = crate::monad::builtin::lit_type(tc, &l)?;
        crate::conversion::equal_type(tc, a, lt)
    })?;
    let lid = tc.st.terms.intern_literal(lit.clone());
    // `rho = singletonS (size delta2) (litP lit)`: upstream's `litP` gives
    // the literal the default `LitPatternInfo`, priority 0.  The matcher
    // supplies that (and its own reading for a `Nat` literal, which upstream
    // never splits on); see `patterns::r#match`.
    let lp = Pattern::LitP(PatternInfoId(0), lid);
    let rho3 = PatSubst::cons(lp, PatSubst::Id);
    rebuild(tc, st, delta1.clone(), delta2, rho3)
}

/// `univFibrancy` (`Syntax/Internal/Univ.hs:89`) lifted to a whole sort, as
/// `isFibrant'` and `isCoFibrantSort` (`TypeChecking/Irrelevance.hs:421`,
/// `:441`) read it.
///
/// The two differ on exactly two rows, so they are one table here with two
/// columns rather than two tables that could drift apart:
///
/// | sort | `isFibrant'` | `isCoFibrantSort` |
/// |---|---|---|
/// | `Univ u _`, `Inf u _` | `univFibrancy u == IsFibrant` | the same |
/// | `LockUniv` | `False` | **`True`** |
/// | `IntervalUniv` | `False` | **`True`** |
/// | `SizeUniv`, `LevelUniv`, `DefS`, `DummyS` | `False` | `False` |
/// | `PiSort`/`FunSort`/`UnivSort`/`MetaS` | `__IMPOSSIBLE__` (reduced away) | the same |
///
/// `None` is the `__IMPOSSIBLE__` row *and* the blocked row: upstream reaches
/// neither because `ifBlocked` has already peeled the first and `reduce` the
/// second.  Here a sort that still reduces to one of those four after
/// [`crate::conversion::sorts::reduce_sort`] is a sort this build cannot
/// classify, and the caller refuses rather than guessing a `bool` — which of
/// the two guesses would be wrong depends on which column you are in, so
/// there is no safe default to pick.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Fibrancy {
    fibrant: bool,
    cofibrant: bool,
}

fn fibrancy(tc: &mut Tc<'_>, s: crate::syntax_internal::SortId) -> Option<Fibrancy> {
    use crate::syntax_internal::{Sort, Univ};
    let both = |b: bool| {
        Some(Fibrancy {
            fibrant: b,
            cofibrant: b,
        })
    };
    match tc.st.terms.view_sort(s) {
        // `univFibrancy`: `UProp` and `UType` are `IsFibrant`, `USSet` is
        // `IsStrict`.  Same row in both functions.
        Sort::Univ(u, _) | Sort::Inf(u, _) => both(u != Univ::USSet),
        Sort::LockUniv | Sort::IntervalUniv => Some(Fibrancy {
            fibrant: false,
            cofibrant: true,
        }),
        Sort::SizeUniv | Sort::LevelUniv | Sort::DefS(..) | Sort::DummyS(_) => both(false),
        Sort::PiSort(..)
        | Sort::FunSort(..)
        | Sort::UnivSort(_)
        | Sort::MetaS(..) => None,
    }
}

/// `checkSortOfSplitVar`'s `Just UType{} -> whenM isTwoLevelEnabled
/// checkFibrantSplit` arm (`Rules/LHS.hs:2091`, `:2113`):
///
/// ```haskell
/// checkFibrantSplit
///   | IsRecord _ <- dr       = return ()
///   | Just target <- mtarget = do
///     checkIsFibrant target
///     let loop EmptyTel = pure ()
///         loop (ExtendTel a tel) = do
///           checkIsCoFibrant (unDom a)
///           underAbstractionAbs a tel loop
///     loop tel
///   | otherwise              = splitOnFibrantError Nothing
/// ```
///
/// # What this is actually about, and why it is not decoration
///
/// With `--two-level` (or `--cubical`, which implies it — see
/// [`crate::monad::options::PragmaOptions::two_level_enabled`]) the sorts
/// split into *fibrant* ones, `Set`/`Prop` and their ω forms, and *strict*
/// ones, `SSet`/`SSetω`.  Eliminating a fibrant type into a strict one is the
/// two-level system's central prohibition: it is what stops a strict equality
/// from being transported along a fibrant one.  `~/agda/test/Fail/Issue4951a`
/// is four lines of it —
///
/// ```agda
/// {-# OPTIONS --two-level #-}
/// data Unitω : Setω  where tt : Unitω
/// data SUnit : SSet  where tt : SUnit
/// f3 : Unitω → SUnit
/// f3 tt = tt
/// ```
///
/// — and `agda` 2.9.0 rejects it `[SortOfSplitVarError]`.
///
/// **This build accepted it, and accepted it without any `Agda.Primitive`
/// import at all.**  The same file with `Unit : Set` in place of `Unitω`
/// needs nothing but `--two-level`, because `importPrimitives` puts `SSet` in
/// the implicit using-list as soon as `isTwoLevelEnabled`, and it exited 0
/// here while `agda` gave `[SortOfSplitVarError]`.  So this is not a hole the
/// `Agda.Primitive` refusal in `agda_cli::pipeline` was guarding; that
/// refusal merely kept `Issue4951a`/`Issue4951b` from *reaching* the checker,
/// and `scripts/prim-import-oracle.sh`'s `RejFibrantSplit` pins the spelling
/// that reached it all along.
///
/// # Where it deviates: an unblocked unclassifiable sort refuses
///
/// Upstream's two predicates return a `Bool` for every sort a reduced,
/// unblocked `Sort` can be, because the four compound rows are
/// `__IMPOSSIBLE__` there.  This port has no such guarantee, so [`fibrancy`]
/// answers `None` for them and the split is refused with `NotImplemented`.
///
/// `isFibrant'`'s `Left b` row (a *blocked* sort, `ifBlocked (getSort s)`)
/// is ported: the split raises `SortOfSplitVarError (Just b)`, which
/// `catchIlltypedPatternBlockedOnMeta` turns into a postponed definition
/// (`CheckFunDef`).  Measured against `agda` 2.9.0:
///
/// * `~/agda/test/Succeed/Issue4899` — `f : (x : Unit) → _` under `--cubical`,
///   split on `unit` while the codomain is still a meta.  `agda` **accepts**:
///   the check is postponed, the meta is later solved to `x ≡ x`, and the
///   re-run finds a fibrant target.
/// * The same file with the meta solved to an `SSet` type is
///   `[SortOfSplitVarError]` on the re-run, and with the meta left unsolved
///   `[UnsolvedConstraints]` (`scripts/fibrancy-postpone-oracle.sh`).
///
/// # `isInterval`
///
/// `checkIsCoFibrant`'s `Right False` arm is `unlessM (isInterval t)`, i.e.
/// the interval itself is admissible as a domain even though its *sort* said
/// no.  It cannot fire: `IntervalUniv` is already `cofibrant = true` in the
/// table above, so a type whose sort is `IntervalUniv` never reaches the
/// `Right False` arm.  It is upstream's belt-and-braces and is deliberately
/// not transcribed — writing it would mean writing a function with no
/// reachable caller, which is this project's signature defect.
pub(crate) fn check_fibrant_split(
    tc: &mut Tc<'_>,
    dr: DataOrRecord,
    asort: crate::syntax_internal::SortId,
    full_tel: &Telescope,
    delta2: &Telescope,
    target: Option<Type>,
) -> TCM<()> {
    // `case sortUniv sa of Just UType{} -> whenM isTwoLevelEnabled …`.  The
    // caller has already handled `Just UProp{}` and every `Nothing`; `Just
    // USSet{}` is upstream's `return ()`, so only the `UType` row reaches
    // here and only under the option.
    if !tc.st.pragma_options().two_level_enabled() {
        return Ok(());
    }
    if !matches!(
        tc.st.terms.view_sort(asort),
        crate::syntax_internal::Sort::Univ(crate::syntax_internal::Univ::UType, _)
            | crate::syntax_internal::Sort::Inf(crate::syntax_internal::Univ::UType, _)
    ) {
        return Ok(());
    }
    // `| IsRecord _ <- dr = return ()`.
    if dr == DataOrRecord::IsRecord {
        return Ok(());
    }
    let Some(target) = target else {
        // `| otherwise = splitOnFibrantError Nothing`.
        return crate::rules::type_error(tc, TypeError::SortOfSplitVarError(None));
    };

    // `checkIsFibrant target`, and then `loop tel` over Δ₂.  Both are stated
    // in the context Δ₁(x:A)Δ₂ -- upstream is inside `addContext delta1` and
    // `underAbstractionAbs` walks into Δ₂ one binder at a time, which is the
    // same context this reaches by adding the whole of `st.tel` at once.
    // Only sorts are read, and a sort does not change shape under a context
    // extension, so the flattening is safe; it is done because `reduce_sort`
    // needs *some* context for a sort that mentions a variable of Δ₁.
    let tel = full_tel.clone();
    let doms: Vec<DomId> = delta2.entries.iter().map(|e| e.dom).collect();
    // Each verdict carries the sort's blocker: `isFibrant'` and
    // `isCoFibrantSort` open with `ifBlocked (getSort s)`, and a blocked sort
    // is their `Left b` (`Irrelevance.hs:423`, `:443`).
    type Verdict = (Option<Fibrancy>, crate::syntax_internal::Blocker);
    let verdicts: Vec<(Verdict, Vec<Verdict>)> =
        tc.add_context_tele(&tel, |tc| {
            let tb = crate::conversion::sorts::reduce_sort(tc, target.sort)?;
            let tf = (fibrancy(tc, tb.clone().ignore()), tb.blocker());
            let mut ds = Vec::with_capacity(doms.len());
            for d in &doms {
                let dt = crate::rules::term::dom_type(tc, *d);
                let sb = crate::conversion::sorts::reduce_sort(tc, dt.sort)?;
                ds.push((fibrancy(tc, sb.clone().ignore()), sb.blocker()));
            }
            TCM::Ok(vec![(tf, ds)])
        })?;
    let (tf, ds) = &verdicts[0];

    // `checkIsFibrant t = isFibrant' t >>= \case
    //    Left b -> splitOnFibrantError $ Just b; …` (`Rules/LHS.hs:2137`).
    // The blocked case is a `softTypeError` carrying the blocker, which
    // `catchIlltypedPatternBlockedOnMeta` (`Rules/Term.hs:1028`) turns into a
    // postponed `CheckFunDef` / pattern lambda (test/Succeed/Issue4899, a
    // `helper : _` with a `with` in cubical Vec.OperationsNat).  Anywhere it
    // is not caught it is an ordinary rejection, as upstream.
    match tf {
        (_, b) if !b.is_never() => {
            return crate::rules::type_error(tc, TypeError::SortOfSplitVarError(Some(b.clone())));
        }
        (None, _) => {
            return Err(TCErr::NotImplemented(
                "a two-level fibrancy check on a target whose sort this build \
                 cannot classify (checkSortOfSplitVar's checkIsFibrant on an \
                 unblocked PiSort/FunSort/UnivSort/MetaS, __IMPOSSIBLE__ \
                 upstream)",
            ));
        }
        (Some(f), _) if !f.fibrant => {
            return crate::rules::type_error(tc, TypeError::SortOfSplitVarError(None))
        }
        (Some(_), _) => {}
    }
    for d in ds {
        match d {
            // `checkIsCoFibrant`'s `Left b -> splitOnFibrantError' t $ Just b`.
            (_, b) if !b.is_never() => {
                return crate::rules::type_error(tc, TypeError::SortOfSplitVarError(Some(b.clone())));
            }
            (None, _) => {
                return Err(TCErr::NotImplemented(
                    "a two-level fibrancy check on a telescope entry whose sort \
                     this build cannot classify (checkSortOfSplitVar's \
                     checkIsCoFibrant)",
                ))
            }
            (Some(f), _) if !f.cofibrant => {
                return crate::rules::type_error(tc, TypeError::SortOfSplitVarError(None))
            }
            (Some(_), _) => {}
        }
    }
    Ok(())
}

/// The universe of `d`'s *principal* sort, as far as it can be read without
/// reduction: issue #7503's `dataSort` for a data type, the sort
/// `defType d `piApplyM` pars` ends in for a record (`isDataOrRecordType`,
/// `Rules/LHS.hs:1680`, `:1686`).
///
/// Both are the sort the definition's type ends in, past its whole
/// telescope.  Only the universe is read, and `Univ u _` / `Inf u _` name it
/// syntactically whatever their level mentions, so no reduction, and no
/// context for the telescope's variables, is needed.  Any other shape is
/// `None`, and the caller falls back to the split variable's own sort.
fn principal_univ(tc: &mut Tc<'_>, d: QNameId) -> Option<crate::syntax_internal::Univ> {
    let ty = tc.st.def_id(d).and_then(|i| tc.st.definition(i))?.ty.get();
    let (_, end) = crate::telescope::tele_view(&mut tc.st.terms, ty);
    let Term::Sort(s) = tc.st.terms.view(end.term) else {
        return None;
    };
    tc.st.terms.view_sort(s).univ()
}

/// `checkSortOfSplitVar`'s `Just UProp{} -> checkPropSplit` arm
/// (`Rules/LHS.hs:2090`, `:2099`):
///
/// ```haskell
/// checkPropSplit
///   | IsRecord InductionAndEta { recordInduction=Nothing } <- dr = return ()
///   | Just target <- mtarget = checkIsProp target
///   | otherwise              = splitOnPropError dr
/// checkIsProp t = runBlocked (isPropM t) >>= \case
///   Left b      -> splitOnPropError dr -- TODO
///   Right False -> splitOnPropError dr
///   Right True  -> return ()
/// splitOnPropError dr = softTypeError $ SplitInProp dr
/// ```
///
/// Returns `Ok(())` when the split is not a `Prop` split at all, or is an
/// allowed one.  `sa` is upstream's `sortUniv sa`, taken from `d`'s principal
/// sort (issue #7503, [`principal_univ`]); where that cannot be read off,
/// from `asort`, the split variable's own reduced sort.  If *either* says
/// `Prop` the split is treated as a `Prop` split: the two agree on every
/// well-formed input, and where they did not, the `Prop` reading is the one
/// that rejects more.
///
/// The target's sort is classified after `reduce_sort` under `full_tel`
/// (Δ₁(x:A)Δ₂, as [`check_fibrant_split`] does).  `UProp` passes; any other
/// universe, `SizeUniv`, `LockUniv`, `IntervalUniv` or `LevelUniv` is
/// upstream's `Right False`, `SplitInProp`.  A sort this port cannot
/// classify (a `MetaS`, or a `PiSort`/`FunSort`/`UnivSort`/`DefS` that did not
/// reduce) is refused with `NotImplemented`: upstream reports `SplitInProp`
/// for a blocked sort too, but a stuck sort *here* may be one upstream's
/// reducer gets through to `Prop`, and claiming its error would be a guess.
///
/// Wrongly passing here is large elimination out of a proposition — `Prop`'s
/// definitional irrelevance then equates the constructors and proves `⊥`.
pub(crate) fn check_prop_split(
    tc: &mut Tc<'_>,
    dr: DataOrRecord,
    d: QNameId,
    asort: crate::syntax_internal::SortId,
    full_tel: &Telescope,
    target: Option<Type>,
) -> TCM<()> {
    use crate::syntax_internal::{Sort, Univ};
    let a_prop = tc.st.terms.view_sort(asort).is_prop();
    let p_prop = principal_univ(tc, d) == Some(Univ::UProp);
    if !(a_prop || p_prop) {
        return Ok(());
    }
    // `| IsRecord InductionAndEta { recordInduction=Nothing } <- dr = return ()`:
    // a record declared neither `inductive` nor `coinductive`.
    if dr == DataOrRecord::IsRecord {
        let undeclared = matches!(
            tc.st.def_id(d).and_then(|i| tc.st.definition(i)).map(|def| &def.the_def),
            Some(Defn::Record(r)) if r.induction.is_none()
        );
        if undeclared {
            return Ok(());
        }
    }
    // `| otherwise = splitOnPropError dr`.
    let Some(target) = target else {
        return crate::rules::type_error(tc, TypeError::SplitInProp);
    };
    let tel = full_tel.clone();
    let ts = tc.add_context_tele(&tel, |tc| {
        crate::conversion::sorts::reduce_sort(tc, target.sort)
    })?;
    let ts = ts.ignore();
    match tc.st.terms.view_sort(ts) {
        Sort::Univ(Univ::UProp, _) | Sort::Inf(Univ::UProp, _) => Ok(()),
        Sort::Univ(..)
        | Sort::Inf(..)
        | Sort::SizeUniv
        | Sort::LockUniv
        | Sort::IntervalUniv
        | Sort::LevelUniv => crate::rules::type_error(tc, TypeError::SplitInProp),
        Sort::PiSort(..)
        | Sort::FunSort(..)
        | Sort::UnivSort(_)
        | Sort::MetaS(..)
        | Sort::DefS(..)
        | Sort::DummyS(_) => Err(TCErr::NotImplemented(
            "splitting a Prop-sorted variable into a target whose sort this \
             build cannot classify (checkSortOfSplitVar's isPropM)",
        )),
    }
}

/// The failure half of `isDataOrRecordType` (`Rules/LHS.hs:1667-1742`): the
/// split type is not a data or record type, so say why.  Called in the
/// context Δ₁ the type lives in, once [`is_data_or_record_type`] has said
/// `None`.
///
/// ```haskell
/// isDataOrRecordType a0 = ifBlocked a0 blocked $ \case
///   ReallyNotBlocked -> \ a -> case unEl a of
///     Def d es -> … case theDef def of
///       AbstractDefn{} -> hardTypeError $ SplitOnAbstract d
///       Axiom{}        -> hardTypeError =<< notData
///       DataOrRecSig{} -> hardTypeError $ SplitOnUnchecked d
///       Function{}     -> hardTypeError =<< notData
///       Primitive{}    -> hardTypeError =<< notData
///       PrimitiveSort{} -> hardTypeError =<< notData
///     Var{}      -> softTypeError =<< notData
///     Pi{}       -> hardTypeError =<< notData
///     Sort{}     -> hardTypeError =<< notData
///   StuckOn{}        -> \ _a -> softTypeError =<< notData
///   AbsurdMatch{}    -> \ _a -> softTypeError =<< notData
///   MissingClauses{} -> \ _a -> hardTypeError =<< notData
///   where
///   notData      = liftTCM $ SplitError . NotADatatype <$> buildClosure a0
///   blocked b _a = softTypeError =<< do liftTCM $ SplitError . BlockedType b <$> buildClosure a0
/// ```
///
/// # What is ported and what stays a refusal
///
/// `NotADatatype` is raised for the shapes whose classification does not
/// depend on this port's reducer being as complete as upstream's: a variable,
/// a `Pi`, a sort, a postulate (`Axiom`), and a neutral application stuck on
/// a variable or an absurd match.  Each is an error upstream too, so the
/// worst this can do is name a different error than `agda` would.
///
/// A type **blocked on a meta** raises the soft `SplitError.BlockedType`, for
/// `catchIlltypedPatternBlockedOnMeta` (`Rules/Term.hs:1011`) to catch and
/// postpone on; see `rules::term::catch_illtyped_pattern_blocked_on_meta`.
///
/// Refused instead:
///
/// * **a `Function` or `Primitive` head, or `MissingClauses`.**  Upstream
///   reaches these only when the definition genuinely does not reduce; here
///   it may also be this port's reducer stopping short, or an imported
///   definition the cone could not check.
/// * **`DataOrRecSig`** (`SplitOnUnchecked`).  In an import cone with holes
///   a data declaration whose definition was rolled back is left as a bare
///   signature, so the verdict would not be upstream's.  (`AbstractDefn` is
///   `SplitOnAbstract`, read through the mode-sensitive `visible_def`.)
///
/// # Soft and hard
///
/// Upstream's hard errors escape the split loop; here every error travels
/// back through [`check_lhs`]'s accumulator (see [`split_rest`]'s note on
/// `ComatchingDisabledForRecord`).  The hard cases are stable — a `Pi`, a
/// sort or a postulate does not become a data type when another split
/// instantiates a variable — so the clause is rejected either way and only
/// the error reported can differ.
fn not_a_datatype<T>(tc: &mut Tc<'_>, a: Type) -> TCM<T> {
    use crate::syntax_internal::{Blocked, NotBlocked};
    let b = crate::reduce::whnf(tc, a.term)?;
    let not_data = |tc: &mut Tc<'_>| {
        let t = tc.st.terms.promote_ty(a);
        crate::rules::type_error(
            tc,
            TypeError::SplitError(crate::monad::base::SplitError::NotADatatype(t)),
        )
    };
    let refuse = |why: &'static str| -> TCM<T> { Err(TCErr::NotImplemented(why)) };
    match b {
        // `blocked b _a = softTypeError =<< do liftTCM $ SplitError .
        //  BlockedType b <$> buildClosure a0`.  Caught by
        // `catchIlltypedPatternBlockedOnMeta` around the expression being
        // checked, which postpones it; see `rules::term`.
        Blocked::Blocked(b, _) => {
            let t = tc.st.terms.promote_ty(a);
            crate::rules::type_error(
                tc,
                TypeError::SplitError(crate::monad::base::SplitError::BlockedType(b, t)),
            )
        }
        Blocked::NotBlocked(NotBlocked::StuckOn(_) | NotBlocked::AbsurdMatch, _) => not_data(tc),
        Blocked::NotBlocked(NotBlocked::MissingClauses(_), _) => refuse(
            "constructor pattern at a type whose head ran out of clauses \
             (isDataOrRecordType's MissingClauses)",
        ),
        // `Underapplied{} -> __IMPOSSIBLE__` upstream.  Reached here by a copattern
        // definition whose earlier clauses are not yet in the signature
        // (`test/Succeed/Issue1366a`; upstream adds each checked clause before
        // the next, which this port does not), so it is a gap, not a bug.
        Blocked::NotBlocked(NotBlocked::Underapplied, _) => refuse(
            "constructor pattern at an under-applied type (a copattern definition \
             whose earlier clauses are not in the signature yet)",
        ),
        Blocked::NotBlocked(NotBlocked::ReallyNotBlocked, t) => match tc.st.terms.view(t) {
            Term::Var(..) | Term::Pi(..) | Term::Sort(..) => not_data(tc),
            Term::Def(d, _) => {
                // `getConstInfo d`, mode-sensitively: an `abstract` definition
                // that is not accessible here reads as `AbstractDefn`.
                // (A clone, on the error path only.)
                let def = crate::opacity::visible_defn(tc.st, &tc.env, d);
                match def.as_ref() {
                    Some(Defn::Axiom { .. }) => not_data(tc),
                    // `DataOrRecSig{} -> hardTypeError $ SplitOnUnchecked d`
                    // (`Rules/LHS.hs:1698`).  An import whose definition this
                    // build skipped leaves the same shape behind, but such a
                    // cone demotes the verdict (`agda-cli`'s `verdict_in_cone`).
                    Some(Defn::DataOrRecSig { .. }) => {
                        crate::rules::type_error(tc, TypeError::SplitOnUnchecked(d))
                    }
                    // `AbstractDefn{} -> hardTypeError $ SplitOnAbstract d`
                    // (`Rules/LHS.hs:1692`); `is_data_or_record_type` raises it
                    // first, so this is the same verdict for the same reason.
                    Some(Defn::AbstractDefn(_)) => {
                        crate::rules::type_error(tc, TypeError::SplitOnAbstract(d))
                    }
                    _ => refuse(
                        "constructor pattern at a type headed by a definition this \
                         build does not reduce to a data or record type (a function, \
                         a primitive, or a projection-eliminated data type)",
                    ),
                }
            }
            _ => refuse("constructor pattern at a type of an unexpected shape"),
        },
    }
}

/// `splitCon`.
fn split_con(
    tc: &mut Tc<'_>,
    mf: LetOrClause,
    st: &LHSState,
    delta1: &Telescope,
    dom: DomId,
    delta2: &Telescope,
    // `ambC`: `Just` for a constructor pattern, `Nothing` for a record
    // pattern (`A.RecP`).
    amb: Option<&a::name::AmbiguousQName>,
    // `A.conPatLazy cpi == A.ConPatLazy`: the pattern was written `.c ps`.
    lazy: bool,
    // `focusPat`: the `A.ConP` or `A.RecP` being split on.
    focus: &a::Pattern,
) -> TCM<LHSState> {
    let info = tc.st.terms.arg_info(tc.st.terms.dom(dom).info).clone();
    // "We cannot split on (shape-)irrelevant arguments."
    if !agda_syntax::common::usable_relevance(&info) {
        // `Rules/LHS.hs:1310`/`:1363`: `unless (usableRelevance info) $
        // addContext delta1 $ softTypeError $ SplitOnIrrelevant dom`.
        return crate::rules::type_error(tc, TypeError::SplitOnIrrelevant);
    }
    let a = crate::rules::term::dom_type(tc, dom);
    let d1 = delta1.clone();
    let n1 = delta1.len() as u32;

    let (dr, d, pars, ixs) = {
        let r = tc.add_context_tele(&d1, |tc| is_data_or_record_type(tc, a))?;
        match r {
            Some(x) => x,
            None => return tc.add_context_tele(&d1, |tc| not_a_datatype(tc, a)),
        }
    };

    // `checkMatchingAllowed mf d dr` — "No splitting on e.g. coinductive
    // constructors."  For a record it is the guard that keeps a match on a
    // coinductive constructor out.  That is not a message-quality matter: a
    // clause that matches on a coinductive record's constructor has forced the
    // value, and the guardedness checker's whole argument is that it cannot be.
    //
    // For a `data` type it is the `IsData` arm (`Rules/LHS.hs:1633-1639`):
    // `LetLHS -> typeError ShouldBeRecordPattern`, `ClauseLHS{} -> return ()`.
    // That is what makes a `let` pattern irrefutable: a constructor of a data
    // type is refused whatever the number of constructors.
    match dr {
        DataOrRecord::IsRecord => check_matching_allowed(tc, d)?,
        DataOrRecord::IsData => {
            if let LetOrClause::LetLHS = mf {
                return crate::rules::type_error(tc, TypeError::ShouldBeRecordPattern);
            }
        }
    }

    // A split on a higher inductive type binds a path constructor's interval
    // arguments as `IApplyP`s (below), and its soundness rests on
    // `checkIApplyConfluence_` running over the **covering** clauses
    // (`crate::iapply_confluence`): `f base = true ; f x = false` on the
    // circle is the program that would be accepted otherwise.
    //
    // An *indexed* one takes the same path: upstream's `splitCon` has nothing
    // specific to it.  The indices are unified in Δ₁Γ, Γ including a path
    // constructor's interval binders, by the same `unifyIndices` as for any
    // family, and those binders are `IApplyP`s whatever `rho0` does to their
    // endpoints (`telePatterns gamma boundary` below).  Its coverage adds the
    // `hcomp` clause and `createMissingIndexedClauses`'s `transpX-D` clauses
    // (`crate::coverage::indexed`, `crate::coverage::trx_clauses`).

    // "The constructor should construct an element of this datatype."
    //
    // ```haskell
    // (c, b) <- liftTCM $ addContext delta1 $ case ambC of
    //   Just ambC -> disambiguateConstructor ambC d pars
    //   Nothing   -> getRecordConstructor d pars a
    // ```
    let (c, b) = tc.add_context_tele(&d1, |tc| match amb {
        Some(amb) => disambiguate_constructor(tc, amb, d, &pars),
        None => get_record_constructor(tc, d, &pars, a),
    })?;

    // "Don't split on lazy (non-eta) constructor" (`Rules/LHS.hs:1407-1411`):
    // a dotted constructor pattern must have been forced by unification, so
    // reaching a split on it is `ForcedConstructorNotInstantiated`, unless
    // the type is an eta record.
    if lazy && !crate::conversion::is_eta_record(tc, d) {
        return crate::rules::type_error(tc, TypeError::ForcedConstructorNotInstantiated);
    }

    // `addContext delta1 $ checkSortOfSplitVar dr a' delta2 (Just target)`
    // (`Rules/LHS.hs:1395`), its `Just UProp{}` arm: [`check_prop_split`].
    let asort = crate::conversion::sorts::reduce_sort(tc, a.sort)?.ignore();
    check_prop_split(tc, dr, d, asort, &st.tel, Some(st.target))?;
    // `Just UType{} -> whenM isTwoLevelEnabled checkFibrantSplit`, the other
    // arm of the same `case sortUniv sa of`.  `st.target` is upstream's
    // `Just target` at `Rules/LHS.hs:1395`; the context it is stated in is
    // `st.tel`, i.e. Δ₁(x:A)Δ₂, which is what [`check_fibrant_split`] adds.
    check_fibrant_split(tc, dr, asort, &st.tel, delta2, Some(st.target))?;

    // "Jesper, 2019-09-13: if the data type we split on is a strict set, we
    //  locally enable --with-K during unification." (`Rules/LHS.hs:1398`).
    // `withKIfStrict` wraps exactly the `unifyIndices` call below.
    let split_on_strict = unify::is_strict_data_sort(tc, asort);

    // "The type of the constructor will end in an application of the datatype."
    //
    // `(TelV gamma (El _ ctarget), boundary) <- telViewPathBoundary b`
    // (`Rules/LHS.hs:1414`): a path constructor's type ends in one or more
    // paths whose lines are the data type, and each becomes an interval
    // binder of Γ with its boundary.  For a point constructor the boundary is
    // empty and this is the plain `Pi` view.
    let (gamma, ctarget, boundary) = tc.add_context_tele(&d1, |tc| {
        tel_view_up_to_path_boundary(tc, usize::MAX, b)
    })?;
    // "Andreas 2010-09-07 propagate relevance info to new vars /
    //  Andreas 2018-10-17 propagate modality": the variables a split binds are
    // no more usable than the thing that was split on.  Skipping this would let
    // a match on an erased or irrelevant argument hand out unrestricted
    // variables, which is a wrong accept with no symptom.
    // "Get names for the constructor arguments from the user patterns"
    // (`Rules/LHS.hs:1422-1434`):
    //
    // ```haskell
    // gamma <- liftTCM $ case focusPat of
    //   A.ConP _ _ ps -> do
    //     ps <- insertImplicitPatterns ExpandLast ps gamma
    //     return $ useNamesFromPattern ps gamma
    //   A.RecP _ _ fs -> do
    //     ... ps <- insertMissingFieldsFail ConORec d (const $ A.WildP empty) fs axs
    //     ps <- insertImplicitPatterns ExpandLast ps gamma
    //     return $ useNamesFromPattern ps gamma
    // ```
    //
    // Only the binder *names* change. They are what `getDefinition` shows in
    // a clause telescope (a wildcard argument is `x`, issue 1848). The
    // insertions are run speculatively, and if they fail the names are left
    // alone: the same patterns are expanded again on the path that
    // decomposes them, which raises the error there, as before.
    let gamma = {
        let ps = match focus {
            a::Pattern::ConP(cp) => Some(cp.args.to_vec()),
            a::Pattern::RecP(rp) => {
                let mark = tc.st.undo_mark();
                match insert_missing_fields_pat(tc, d, &rp.fields) {
                    Ok(ps) => {
                        tc.st.commit(mark);
                        Some(ps)
                    }
                    Err(_) => {
                        tc.st.rollback(mark);
                        None
                    }
                }
            }
            _ => None,
        };
        match ps {
            None => gamma,
            Some(ps) => {
                let gpi = crate::telescope::tele_pi(&mut tc.st.terms, Tier::Scratch, &gamma, ctarget);
                let mark = tc.st.undo_mark();
                let r = tc.add_context_tele(&d1, |tc| {
                    insert_implicit_patterns_t(tc, crate::rules::ExpandHidden::ExpandLast, ps, gpi)
                });
                match r {
                    Ok(ps) => {
                        tc.st.commit(mark);
                        use_names_from_pattern(tc, &ps, &gamma)
                    }
                    Err(_) => {
                        tc.st.rollback(mark);
                        gamma
                    }
                }
            }
        }
    };
    let gamma = compose_modality_onto(tc, &info, &gamma);
    let ng = gamma.len() as u32;
    // `cixs` with their `ArgInfo`s, for the message of a stuck unification.
    let cixs_args: Vec<(agda_syntax::common::ArgInfo, TermId)> = {
        let bt = tc.add_context_tele(&d1, |tc| {
            tc.add_context_tele(&gamma, |tc| crate::reduce::whnf(tc, ctarget.term))
        })?;
        let head = bt.ignore();
        let Term::Def(d2, es) = tc.st.terms.view(head) else {
            return Err(TCErr::NotImplemented(
                "constructor whose target is not a datatype application",
            ));
        };
        if d2 != d {
            return crate::monad::base::impossible();
        }
        let es: Vec<Elim> = tc.st.terms.elims(Tier::of(head.raw()), es).to_vec();
        let Some(args) = crate::conversion::all_apply_elims(&es) else {
            return Err(TCErr::NotImplemented("constructor target with a projection"));
        };
        args[pars.len().min(args.len())..]
            .iter()
            .map(|(i, u)| (tc.st.terms.arg_info(*i).clone(), *u))
            .collect()
    };
    let cixs: Vec<TermId> = cixs_args.iter().map(|(_, u)| *u).collect();

    // Δ₁Γ, and the index telescope raised into it.
    let mut delta1_gamma = delta1.clone();
    delta1_gamma.entries.extend(gamma.entries.iter().copied());
    let ixs2: Vec<TermId> = ixs
        .iter()
        .map(|u| crate::substitute::raise(&mut tc.st.terms, Tier::Scratch, ng, *u))
        .collect();
    // The type of the indices: `(defType d `piApply` pars)`, raised.
    let da = {
        let Some(ddef) = tc.st.def_id(d).and_then(|i| tc.st.definition(i)) else {
            return crate::monad::base::impossible();
        };
        let dty = ddef.ty.get();
        let Some(t) = crate::telescope::pi_apply(&mut tc.st.terms, Tier::Scratch, dty, &pars) else {
            return crate::monad::base::impossible();
        };
        let rho = raise_s(&mut tc.st.terms, ng);
        apply_subst_type(&mut tc.st.terms, Tier::Scratch, rho, t)
    };

    // `ixs'` with `ArgInfo`s: `isDataOrRecordType`'s `ixs` are the
    // arguments of the reduced type `a` (`mustAllApplyElims es`), raised
    // past `gamma`.  Read again here (only while error rendering records),
    // as [`is_data_or_record_type`] returns the bare terms.
    let ixs2_args: Vec<(agda_syntax::common::ArgInfo, TermId)> = if crate::error_pretty::recording(tc) {
        let infos = tc.add_context_tele(&d1, |tc| -> TCM<Option<Vec<agda_syntax::common::ArgInfo>>> {
            let b = crate::reduce::whnf(tc, a.term)?;
            let head = b.ignore();
            let Term::Def(_, es) = tc.st.terms.view(head) else {
                return Ok(None);
            };
            let es: Vec<Elim> = tc.st.terms.elims(Tier::of(head.raw()), es).to_vec();
            let Some(args) = crate::conversion::all_apply_elims(&es) else {
                return Ok(None);
            };
            Ok(Some(args.iter().map(|(i, _)| tc.st.terms.arg_info(*i).clone()).collect()))
        })?;
        match infos {
            Some(infos) if infos.len() >= ixs2.len() => {
                let skip = infos.len() - ixs2.len();
                infos.into_iter().skip(skip).zip(ixs2.iter().copied()).collect()
            }
            _ => Vec::new(),
        }
    } else {
        Vec::new()
    };

    // `forced = replicate (size delta1) NotForced ++ cforced`;
    // `flex = allFlexVars forced delta1Gamma` (`Rules/LHS.hs:1458-1469`),
    // with `cforced <- ifM (viewTC eMakeCase) (return []) …`: "We ignore
    // forcing for make-case".
    let forced = if tc.env.flags.make_case() {
        vec![crate::monad::state::IsForced::NotForced; delta1.len()]
    } else {
        unify::split_forced(tc, c, delta1.len())
    };
    match unify::unify_indices(tc, &delta1_gamma, da, &cixs, &ixs2, split_on_strict, &forced)? {
        // "Mismatch.  Report and abort." (`Rules/LHS.hs:1511`):
        // `NoUnify neg -> hardTypeError $ ImpossibleConstructor (conName c) neg`.
        UnifyResult::NoUnify(neg) => {
            let name = tc.st.terms.con_head(c).name;
            crate::rules::type_error(tc, TypeError::ImpossibleConstructor(name, neg))
        }
        // `UnifyBlocked block -> stuck (Just block) []` (`Rules/LHS.hs:1513`):
        // the same soft `SplitError`, carrying the blocker, which
        // `catchIlltypedPatternBlockedOnMeta` (`Rules/Term.hs:1029`) reads to
        // postpone the whole definition (`Rules/Def.hs:130-134`).
        UnifyResult::Blocked(bl) => {
            let site = if crate::error_pretty::recording(tc) {
                let name = tc.st.terms.con_head(c).name;
                crate::error_pretty::record_unification_stuck(tc, name, &delta1_gamma, &cixs_args, &ixs2_args, Vec::new())
            } else {
                0
            };
            crate::error_pretty::with_site(
                crate::rules::type_error(
                    tc,
                    TypeError::SplitError(crate::monad::base::SplitError::UnificationStuck(Some(bl))),
                ),
                site,
            )
        }
        UnifyResult::Stuck(why) => Err(TCErr::NotImplemented(why)),
        // "Unclear situation.  Try next split." (`Rules/LHS.hs:1517`):
        // `UnifyStuck errs -> stuck Nothing errs`, a *soft* `SplitError`, so
        // `check_lhs` goes on to the next candidate and reports this only if
        // every split fails.  Reached only when the unifier certifies that
        // upstream's search is stuck as well.
        //
        // `stuck b errs = softTypeError $ SplitError $ UnificationStuck b
        // (conName c) (delta1 `abstract` gamma) cixs ixs' errs`: the payload
        // is recorded for printing only while error rendering records.
        UnifyResult::UnificationStuck(_, errs) => {
            let site = match errs {
                Some(errs) if crate::error_pretty::recording(tc) => {
                    let name = tc.st.terms.con_head(c).name;
                    crate::error_pretty::record_unification_stuck(tc, name, &delta1_gamma, &cixs_args, &ixs2_args, errs)
                }
                _ => 0,
            };
            crate::error_pretty::with_site(
                crate::rules::type_error(
                    tc,
                    TypeError::SplitError(crate::monad::base::SplitError::UnificationStuck(None)),
                ),
                site,
            )
        }
        UnifyResult::Unifies {
            tel: delta1p,
            sigma: rho0,
            ..
        } => {
            // `let (rho1, rho2) = splitS (size gamma) rho0`.  Only `rho1` is
            // used; upstream's `rho2` goes straight to the debug printer.
            // `Δ₁' ⊢ ρ₁ : Δ₁`.
            let rho1 = PatSubst::drop(ng, rho0.clone())?;
            // "Andreas, 2010-09-09, save the type.  It is relative to Δ₁, but
            //  it should be relative to Δ₁'."
            let aprime = rho1.apply_type(tc, a)?;
            // "Also remember if we are a record pattern":
            // `conPRecord = isRec` (`Rules/LHS.hs:1542`, `isRec` from
            // `isDataOrRecordType`, `:1387`).  This used to be `false` for
            // every split; its readers include `properlyMatching` (an eta
            // record match is not a proper one), which made the positivity
            // analysis count `g (A , B) = A` as matching on its argument
            // (`Mixed`, where agda has `++`; `Succeed/Issue1544`).
            let mut cpi = unify::con_pattern_info(
                dr == DataOrRecord::IsRecord,
                Some(agda_syntax::common::Arg::new(info.clone(), aprime)),
            );
            // `conPPrio = prio` (`Rules/LHS.hs:1546`): when this split
            // happened, for clause-by-clause matching (`patterns::r#match`).
            cpi.prio = st.prio;
            // `ConP c cpi $ applySubst rho0 (telePatterns gamma)`.  With
            // `Solution` in play `rho0` is no longer the identity: the
            // constructor's own arguments are the ones the refinement acted on,
            // so a solved index becomes a dot pattern here.
            // `telePatterns gamma boundary`: the interval binders of a path
            // constructor are `IApplyP`s carrying their endpoints (stated in
            // Δ₁Γ, which is where `rho0` acts on them below).
            let args = unify::tele_patterns_boundary(tc, &gamma, &boundary);
            let mut args2 = Vec::with_capacity(args.len());
            for q in args {
                args2.push(map_named_arg(tc, q, |tc, q| {
                    unify::apply_pat_subst_pattern(tc, &rho0, q)
                })?);
            }
            let crho = Pattern::ConP(c, cpi, args2.into_boxed_slice());
            let rho3 = PatSubst::cons(crho, rho1);
            let _ = n1;
            rebuild(tc, st, delta1p, delta2, rho3)
        }
    }
}

/* -------------------------------------------------------------------------- */
/* Leftover patterns and the final checks                                     */
/* -------------------------------------------------------------------------- */

#[derive(Default)]
struct Leftovers {
    /// de Bruijn index -> the user names bound there.
    vars: Vec<(u32, agda_syntax::common::Arg<a::name::Name>)>,
    as_bindings: Vec<AsBinding>,
    dots: Vec<DotPattern>,
    absurds: Vec<AbsurdPattern>,
    /// `otherPatterns`: how many equations were none of the above.
    ///
    /// Upstream keeps the patterns; nothing reads them but
    /// `unless (null otherPats) __IMPOSSIBLE__`, so only the count is kept.
    /// It is non-zero exactly while a split is in progress — see
    /// [`get_leftover_patterns`]'s catch-all arm.
    others: usize,
}

/// `freshNoName r`: a fresh `_`, minted in the type checker's own name space
/// ([`crate::monad::state::TCState::fresh_name_like`]'s), so that it can never
/// be the `NameId` of a name the scope checker handed out — a let binding is
/// found by that id, and a collision would shadow a user variable.
pub(crate) fn fresh_no_name(tc: &mut Tc<'_>, r: agda_syntax::position::Range) -> a::name::Name {
    let id = tc.st.fresh_name_id();
    a::name::Name::make(
        id,
        agda_syntax::concrete::name::Name::NoName {
            range: agda_syntax::position::Range::None,
            id,
        },
        r,
        agda_syntax::common::Fixity_::NONE,
        false,
    )
}

/// `getLeftoverPatterns`.
fn get_leftover_patterns(tc: &mut Tc<'_>, eqs: &[ProblemEq]) -> TCM<Leftovers> {
    let mut out = Leftovers::default();
    let mut work: Vec<ProblemEq> = eqs.to_vec();
    work.reverse();
    while let Some(eq) = work.pop() {
        let info = tc.st.terms.arg_info(tc.st.terms.dom(eq.dom).info).clone();
        let ty = crate::rules::term::dom_type(tc, eq.dom);
        match &eq.pat {
            a::Pattern::VarP(x) => {
                let n = x.un_bind().clone();
                match is_var(tc, eq.term)? {
                    Some(i) => out
                        .vars
                        .push((i, agda_syntax::common::Arg::new(info, n))),
                    None => out.as_bindings.push(AsBinding {
                        name: n,
                        term: eq.term,
                        ty,
                        modality: info.modality.clone(),
                        instance: agda_syntax::common::is_instance(&info),
                    }),
                }
            }
            // ```haskell
            // (A.WildP r)
            //   | isInstance a ->
            //       -- Issue #7392: If the wildcard appears in an instance position
            //       -- and is not already bound as an instance in the context,
            //       -- add it as a let binding.
            //       ifM (isInstanceVar v $ unDom a) (return mempty) $ do
            //         x <- freshNoName (getRange r)
            //         return $ asPattern x v a
            //   | otherwise -> return mempty
            // ```
            // (`Rules/LHS/Problem.hs:324-333`, #7819).  `isInstanceVar v a =
            // isEtaVar v a >>= maybe (pure False) (isInstance <.> domOfBV)`;
            // this module's `is_var` stands for `isEtaVar` as it does in the
            // `VarP` arm.
            a::Pattern::WildP(r) => {
                if agda_syntax::common::is_instance(&info) {
                    let bound_as_instance = match is_var(tc, eq.term)? {
                        Some(i) => {
                            let Some(d) = crate::conversion::elims::dom_of_bv(tc, i) else {
                                return crate::monad::base::impossible();
                            };
                            let di = tc.st.terms.dom(d).info;
                            agda_syntax::common::is_instance(tc.st.terms.arg_info(di))
                        }
                        None => false,
                    };
                    if !bound_as_instance {
                        let range = agda_syntax::position::HasRange::range(&**r);
                        let name = fresh_no_name(tc, range);
                        out.as_bindings.push(AsBinding {
                            name,
                            term: eq.term,
                            ty,
                            modality: info.modality.clone(),
                            instance: true,
                        });
                    }
                }
            }
            a::Pattern::AsP(q) => {
                out.as_bindings.push(AsBinding {
                    name: q.name.un_bind().clone(),
                    term: eq.term,
                    ty,
                    modality: info.modality.clone(),
                    instance: agda_syntax::common::is_instance(&info),
                });
                work.push(ProblemEq {
                    pat: q.pattern.clone(),
                    term: eq.term,
                    dom: eq.dom,
                });
            }
            a::Pattern::DotP(dp) => out.dots.push(DotPattern {
                expr: dp.expr.clone(),
                term: eq.term,
                dom: eq.dom,
            }),
            a::Pattern::AbsurdP(_) => {
                let var = is_var(tc, eq.term)?;
                let range = agda_syntax::position::HasRange::range(&eq.pat);
                out.absurds.push(AbsurdPattern { ty, var, range });
            }
            // `_ -> return $ otherPattern p`.
            //
            // # This used to be `impossible()`, and that was wrong
            //
            // The argument was "the split loop has already refused everything
            // else", and it held only while `getLeftoverPatterns` had a single
            // caller, [`final_checks`], which runs on a *solved* problem.
            // [`partial::split_partial`] is upstream's second caller and runs
            // it **mid-split**, on a problem whose equations still contain the
            // `A.EqualP` being split on — precisely to get the user's names for
            // the interval variables.  Upstream classifies it as an
            // `otherPattern` and never looks at it; only `patternVariables` is
            // read at either call site.  So the count is kept and the check
            // that it is zero stays where upstream puts it, in `final_checks`
            // (`unless (null otherPats) __IMPOSSIBLE__`), instead of being
            // asserted here where it does not hold.
            _ => out.others += 1,
        }
    }
    Ok(out)
}

/// `checkPatternLinearity`: a user name occurring twice must be bound to the
/// same term at the same type.  Returns the equations with the duplicates
/// dropped.
fn check_pattern_linearity(tc: &mut Tc<'_>, eqs: Vec<ProblemEq>) -> TCM<Vec<ProblemEq>> {
    let mut seen: Vec<(a::name::NameId, TermId, Type)> = Vec::new();
    let mut out = Vec::with_capacity(eqs.len());
    let mut work: Vec<ProblemEq> = eqs;
    work.reverse();
    while let Some(eq) = work.pop() {
        match &eq.pat {
            a::Pattern::VarP(x) => {
                let id = x.un_bind().id;
                let ty = crate::rules::term::dom_type(tc, eq.dom);
                if let Some((_, v, b)) = seen.iter().find(|(y, _, _)| *y == id).copied() {
                    // `noConstraints $ equalType (unDom a) b` and
                    // `noConstraints $ equalTerm (unDom a) u v`
                    // (`Rules/LHS.hs:543-546`): a comparison that cannot be
                    // decided here is an error, not a constraint a later
                    // meta solution may discharge.
                    // `traceCall (CheckPatternLinearityType/Value $
                    // A.nameConcrete y)`: the repeated occurrence's range.
                    let yr = crate::monad::base::CallRange::of(agda_syntax::position::HasRange::range(x.un_bind()));
                    let y = &x.un_bind().concrete;
                    crate::error_pretty::pattern_linearity_call(tc, false, y, yr.clone(), |tc| {
                        crate::constraints::no_constraints(tc, |tc| crate::conversion::equal_type(tc, ty, b))
                    })?;
                    crate::error_pretty::pattern_linearity_call(tc, true, y, yr, |tc| {
                        crate::constraints::no_constraints(tc, |tc| crate::conversion::equal_term(tc, ty, eq.term, v))
                    })?;
                } else {
                    seen.push((id, eq.term, ty));
                    out.push(eq);
                }
            }
            a::Pattern::AsP(q) => {
                let x = q.name.clone();
                let inner = q.pattern.clone();
                work.push(ProblemEq {
                    pat: inner,
                    term: eq.term,
                    dom: eq.dom,
                });
                work.push(ProblemEq {
                    pat: a::Pattern::VarP(Box::new(x)),
                    term: eq.term,
                    dom: eq.dom,
                });
            }
            _ => out.push(eq),
        }
    }
    Ok(out)
}

/// `getUserVariableNames`: one name per telescope slot, the rest as
/// as-bindings.
fn get_user_variable_names(
    tc: &mut Tc<'_>,
    tel: &Telescope,
    vars: &[(u32, agda_syntax::common::Arg<a::name::Name>)],
) -> (Vec<Option<a::name::Name>>, Vec<AsBinding>) {
    let n = tel.len();
    let doms = crate::telescope::flatten_tel(&mut tc.st.terms, Tier::Scratch, tel);
    let mut names = Vec::with_capacity(n);
    let mut extra = Vec::new();
    for j in 0..n {
        let i = (n - j - 1) as u32;
        let here: Vec<&agda_syntax::common::Arg<a::name::Name>> = vars
            .iter()
            .filter(|(k, _)| *k == i)
            .map(|(_, x)| x)
            .collect();
        if here.is_empty() {
            names.push(None);
            continue;
        }
        // ```haskell
        // (z:zs) -> do
        //   tellAsBindings $
        //     -- Issue #7392: if the name that we picked comes from an instance argument
        //     -- but we are *not* binding it in an instance position, we should
        //     -- preserve the instance by *also* adding it as a let-binding.
        //     if isInstance z && not (isInstance a) then z:zs else zs
        //   return $ Just (unArg z)
        // where
        //   tellAsBindings = tell . map (\y -> AsB (unArg y) (var i) (setHiding (getHiding y) a))
        // ```
        // (`Rules/LHS/Problem.hs:358-380`, #7819).  The binding is the slot's
        // domain `a` with `y`'s hiding: its modality is the slot's.
        let slot_info = {
            let di = tc.st.terms.dom(doms[j]).info;
            tc.st.terms.arg_info(di).clone()
        };
        let z = here[0];
        let keep_z = agda_syntax::common::is_instance(z) && !agda_syntax::common::is_instance(&slot_info);
        let first = z.thing.clone();
        let told: Vec<&agda_syntax::common::Arg<a::name::Name>> =
            if keep_z { here.clone() } else { here[1..].to_vec() };
        for y in told {
            let v = tc.st.terms.var(Tier::Scratch, i, &[]);
            let ty = crate::rules::term::dom_type(tc, doms[j]);
            extra.push(AsBinding {
                name: y.thing.clone(),
                term: v,
                ty,
                modality: slot_info.modality.clone(),
                instance: agda_syntax::common::is_instance(y),
            });
        }
        names.push(Some(first));
    }
    (names, extra)
}

/// `getUserVariableNames`' share for the slots of the *ambient* context Γ,
/// which this port keeps out of Δ (see [`check_left_hand_side`]'s
/// deviation note).  Must run in `Γ.Δ`; `n` is `size Δ`.
///
/// Upstream's Γ is part of the pattern telescope: `checkLeftHandSide` adds
/// one `A.VarP` per context variable (`cps`, `Rules/LHS.hs:727-731`), so
/// when unification solves a user's pattern variable *to a module
/// parameter* (`f z (refl w)` against `Id x z`, `x` a parameter: `w := x`),
/// `getLeftoverPatterns`' `isEtaVar` sends `w` to that parameter's slot
/// (`Rules/LHS/Problem.hs:329-330`), and `getUserVariableNames`
/// (`Rules/LHS/Problem.hs:359-380`) names the slot `w` — local names sort
/// before parameter names (`PVLocal`/`PVParam`, #3964) — and as-binds the
/// parameter's own name to `var i`.  Here the slot stays the ambient
/// variable under its own name, so the equivalent is the converse
/// as-binding: `w = var i`, at the slot's domain (`AsB (unArg y) (var i)
/// (setHiding (getHiding y) a)`, so the slot's modality, not the pattern
/// position's: `w` may be used exactly where the parameter may).  Without
/// it `w` is bound nowhere and the right-hand side fails with "variable w
/// is not in scope" (TypeTopology `MGS.hlevels`' `a x (refl x)`).
///
/// The instance flag follows `makeVar`: the first local name is the slot's
/// name `z`, a let only when `isInstance z && not (isInstance a)` (#7392);
/// the others are `zs`, each an instance let iff written as one.
fn ambient_variable_names(
    tc: &mut Tc<'_>,
    n: usize,
    vars: &[(u32, agda_syntax::common::Arg<a::name::Name>)],
) -> TCM<Vec<AsBinding>> {
    let mut out = Vec::new();
    let mut seen_slot: Vec<u32> = Vec::new();
    for (i, y) in vars {
        let i = *i;
        if (i as usize) < n {
            continue;
        }
        let (Some(d), Some(ty)) = (
            crate::conversion::elims::dom_of_bv(tc, i),
            crate::conversion::elims::type_of_bv_shifted(tc, i),
        ) else {
            return crate::monad::base::impossible();
        };
        let slot_info = {
            let di = tc.st.terms.dom(d).info;
            tc.st.terms.arg_info(di).clone()
        };
        let first = !seen_slot.contains(&i);
        if first {
            seen_slot.push(i);
        }
        let instance = agda_syntax::common::is_instance(y)
            && (!first || !agda_syntax::common::is_instance(&slot_info));
        let term = tc.st.terms.var(Tier::Scratch, i, &[]);
        out.push(AsBinding {
            name: y.thing.clone(),
            term,
            ty,
            modality: slot_info.modality.clone(),
            instance,
        });
    }
    Ok(out)
}

/// Give the internal patterns the user's names, so that goal displays and
/// `--interaction` show `suc n` rather than `suc _`.
fn rename_pattern_vars(p: &mut DeBruijnPattern, names: &[Option<a::name::Name>]) {
    let n = names.len();
    match p {
        Pattern::VarP(_, x) | Pattern::IApplyP(_, _, _, x) => {
            // `makeVar = maybe deBruijnVar $ deBruijnNamedVar . nameToArgName`
            // (`Rules/LHS.hs:796`): a variable the user did not name is
            // `deBruijnVar`'s, named `underscore` — the name a clause's
            // `Done` binds it under (`λ _ → …` for an under-applied call).
            let j = n.checked_sub(x.index as usize + 1);
            match j.and_then(|j| names.get(j)) {
                Some(Some(nm)) => x.name = agda_utils::intern(&nm.to_arg_name()),
                Some(None) => x.name = agda_utils::intern("_"),
                None => {}
            }
        }
        Pattern::ConP(_, _, ps) | Pattern::DefP(_, _, ps) => {
            for q in ps.iter_mut() {
                rename_pattern_vars(&mut q.thing.thing, names);
            }
        }
        Pattern::DotP(..) | Pattern::LitP(..) | Pattern::ProjP(..) => {}
    }
}

/// `noShadowingOfConstructors` (`Rules/LHS.hs:329`): a user-written pattern
/// variable whose type is a data type, or a record type that can be matched
/// on, with a constructor of the variable's name gets the benign
/// `PatternShadowsConstructor` (issue #6829; an error before 2.6.4).
///
/// ```haskell
/// A.VarP A.BindName{unBind = x} -> when (getOrigin info == UserWritten) $ do
///   mc <- runMaybeT do
///     a  <- lift $ reduce a
///     (d, dr) <- MaybeT $ isDataOrRecord a
///     guard $ patternMatchingAllowed dr
///     cs <- lift $ getConstructors d
///     MaybeT $ pure $ List.find ((A.nameConcrete x ==) . A.nameConcrete . A.qnameName) cs
///   whenJust mc \ c -> setCurrentRange x $
///     warning $ PatternShadowsConstructor (nameConcrete x) c
/// ```
///
/// Precondition: the problem is solved, so the pattern is a variable, a
/// wildcard, an absurd, dot or equality pattern, possibly under `x@`.
fn no_shadowing_of_constructors(tc: &mut Tc<'_>, mf: LetOrClause, eq: &ProblemEq) -> TCM<()> {
    let mut p = &eq.pat;
    while let a::Pattern::AsP(asp) = p {
        p = &asp.pattern;
    }
    let a::Pattern::VarP(x) = p else {
        return Ok(());
    };
    let (info, ty) = {
        let dom = tc.st.terms.dom(eq.dom);
        (dom.info, dom.value)
    };
    // Issue #2859: only a variable the user wrote; parameter refinement makes
    // invisible variable patterns from module parameters.
    if tc.st.terms.arg_info(info).origin != agda_syntax::common::Origin::UserWritten {
        return Ok(());
    }
    let b = crate::reduce::whnf(tc, ty)?;
    let head = b.ignore();
    let Term::Def(d, _) = tc.st.terms.view(head) else {
        return Ok(());
    };
    // `isDataOrRecord`'s `getConstInfo`: an abstract type that is not
    // accessible here is neither.
    let cons: Vec<QNameId> = {
        let Some(def) = tc.st.def_id(d).and_then(|i| crate::opacity::visible_def(tc.st, &tc.env, i)) else {
            return Ok(());
        };
        match &def.the_def {
            Defn::Datatype(dd) => dd.cons.to_vec(),
            Defn::Record(rd) if pattern_matching_allowed(rd) => vec![tc.st.terms.con_head(rd.con_head).name],
            _ => return Ok(()),
        }
    };
    let xn = x.un_bind();
    let Some(c) = cons.into_iter().find(|c| tc.st.terms.qname(*c).name.concrete == xn.concrete) else {
        return Ok(());
    };
    let range = tc.st.side.intern_range(agda_syntax::position::HasRange::range(&xn.concrete));
    let clause = matches!(mf, LetOrClause::ClauseLHS(_));
    crate::warning_pretty::pattern_shadows_constructor(tc, &xn.concrete, c, range, clause);
    Ok(())
}

/// `finalChecks`.
fn final_checks
<R>(
    tc: &mut Tc<'_>,
    mf: LetOrClause,
    st: LHSState,
    user_ps: Option<(&[NamedArg<a::Pattern>], Vec<agda_utils::Symbol>)>,
    orig: Option<(Vec<NamedArg<a::Pattern>>, Vec<agda_utils::Symbol>)>,
    k: impl FnOnce(&mut Tc<'_>, &LHSResult) -> TCM<R>,
) -> TCM<R> {
    if !st.rest.is_empty() {
        return crate::monad::base::impossible();
    }
    let delta = st.tel.clone();
    let (mut names, mut asb, dots, absurds, mut ip) = tc.add_context_tele(&delta, |tc| {
        // `mapM_ noShadowingOfConstructors eqs` (`Rules/LHS.hs:752`).
        for eq in &st.eqs {
            no_shadowing_of_constructors(tc, mf, eq)?;
        }
        // Its calls are traced per variable, in `check_pattern_linearity`.
        let eqs = check_pattern_linearity(tc, st.eqs)?;
        let lo = get_leftover_patterns(tc, &eqs)?;
        // `unless (null otherPats) __IMPOSSIBLE__` (`Rules/LHS.hs:789`): by
        // the time the problem is solved every pattern has been classified.
        if lo.others != 0 {
            return crate::monad::base::impossible();
        }
        let (names, extra) = get_user_variable_names(tc, &delta, &lo.vars);
        let mut asb = lo.as_bindings;
        asb.extend(extra);
        asb.extend(ambient_variable_names(tc, delta.len(), &lo.vars)?);
        Ok::<_, TCErr>((names, asb, lo.dots, lo.absurds, st.ip))
    })?;
    for q in ip.iter_mut() {
        rename_pattern_vars(&mut q.thing.thing, &names);
    }
    mark_absurd_origins(tc, &mut ip, &absurds);
    if let Some((ps, names)) = user_ps {
        mark_inserted_arg_origins(ps, &names, &mut ip);
    }
    if let Some((orig, pi_nms)) = orig {
        fill_pattern_names(&mut ip, &pi_nms);
        ip = transfer_origins(tc, &orig, ip, 0)?;
    }
    let clause_tel_names: Vec<agda_utils::Symbol> = delta.entries.iter().map(|e| e.name).collect();
    let mut tel = delta;
    for (e, nm) in tel.entries.iter_mut().zip(names.iter()) {
        if let Some(nm) = nm {
            e.name = agda_utils::intern(&nm.to_arg_name());
        }
    }
    // A pattern variable the user did not name keeps the telescope's name
    // (`useNamesFromPattern`, `Rules/LHS/ProblemRest.hs:37-55`), and the
    // clause's context is what a `where` block's data and record types take
    // as *hidden* parameters of their constructors and projections.  The
    // reserved name of a visible binder would become matchable by a named
    // argument there, where agda has another name (pickname-oracle
    // RejWildParam), so it never enters a clause's context.
    let reserved = crate::reflection::unquote::picked_name_unknown_symbol();
    if tel.entries.iter().any(|e| e.name == reserved) {
        return Err(TCErr::NotImplemented(
            "a pattern variable named after a binder that pickName named from a name some \
             occurrence of which was renamed (Unquote.hs:201-216; the clause's context names \
             become the hidden parameters of a where block's data and record types)",
        ));
    }
    // Make sure `names` and the telescope agree in length; a mismatch is a bug
    // here, not a user error.
    if names.len() != tel.len() {
        return crate::monad::base::impossible();
    }
    names.truncate(tel.len());

    let result = LHSResult {
        tel: tel.clone(),
        pats: ip,
        has_absurd: !absurds.is_empty(),
        target: st.target,
        as_bindings: std::mem::take(&mut asb),
        var_names: names.clone(),
        psplit: st.psplit,
        clause_tel_names,
    };
    with_lhs_context(tc, &result, |tc| {
        // ```haskell
        // bindAsPatterns asb $ do
        //   mapM_ checkDotPattern dots
        //   mapM_ checkAbsurdPattern absurds
        //   mapM_ checkAnnotationPattern annps
        // -- Issue2303: don't bind asb' for the continuation
        // ret lhsResult
        // ```
        // (`Rules/LHS.hs:834-841`.)  A dot pattern may mention an
        // as-variable: `f n@.n [] = …` (`test/Succeed/AsPatterns`).
        bind_as_patterns(tc, &result.as_bindings, |tc| {
            for d in &dots {
                check_dot_pattern(tc, d)?;
            }
            for x in &absurds {
                // `ensureEmptyType r a`: an `IsEmpty r a` it posts has the
                // pattern's range; its `ShouldBeEmpty` is the clause's.
                crate::empty::ensure_empty_type_at(tc, x.range.clone(), x.ty)?;
            }
            Ok::<_, TCErr>(())
        })?;
        k(tc, &result)
    })
}

/// The one part of `transferOrigins` that runs on every left-hand side here:
/// an absurd pattern's variable gets `PatOAbsurd`, as upstream's
/// `patOrig A.AbsurdP{} = PatOAbsurd` gives it.
///
/// The rest of `transferOrigins` is still make-case only (see
/// [`transfer_origins_for_display`]: the with-function path is tuned to
/// origins being absent). `PatOAbsurd` is safe to add everywhere because its
/// only readers are the printers and `Quote.hs`'s `quotePat`, which reflects
/// such a variable as `absurd i` rather than `var i`. Without it,
/// `getDefinition` would answer `var i` where agda answers `absurd i`.
///
/// The other part of `transferOrigins` that runs on every left-hand side
/// here (`Rules/LHS.hs:799`, `transfers` at `:445-458`), for the arguments
/// at the top and inside the constructor patterns the user wrote
/// (`transfer`'s `ConP` case), in one direction only: an argument the checker
/// inserted (no user pattern matches it, or the matching user pattern was
/// itself inserted by `insertImplicitPatterns`) gets `setOrigin Inserted`.
///
/// Its reader is printing: the clause's patterns are the binders of the
/// lambdas `match'` builds for an under-applied function
/// (`CompiledClause/Match.hs:87`, `foldr lam t (drop m xs)`), and
/// `toConcrete`'s `lamView` drops an inserted hidden lambda (#3238), so
/// `dup'` for `dup' x = x , x` computes to `λ x → x , x`, not
/// `λ {A} x → x , x` (`test/interaction/CopatternTranslation`); and
/// `stripImplicits` drops an inserted implicit of a constructor pattern
/// when an extended lambda's clauses print (`interaction/Issue2076`).  No pattern
/// origin and no name is touched, so `With.hs`'s `strip` (which reads
/// `PatOVar`) sees what it saw before; the rest of `transferOrigins` stays
/// make-case only.  Nothing is changed if the user patterns do not line up.
fn mark_inserted_arg_origins(
    ps: &[NamedArg<a::Pattern>],
    names: &[agda_utils::Symbol],
    ip: &mut [NamedArg<DeBruijnPattern>],
) {
    use agda_syntax::common::{not_visible, Origin};
    // `transfers ps qs`, and `transfer`'s `(A.ConP _ _ ps, ConP c _ qs) ->
    // ConP c cpi <$> transfers ps qs` for the arguments of a constructor
    // pattern the user wrote: an explicit worklist of argument lists, each
    // marked all or nothing (a list whose patterns do not line up is left
    // as it is).  The path of argument indices from the top locates a list.
    let mut marks: Vec<Vec<usize>> = Vec::new();
    let mut work: Vec<(Vec<usize>, &[NamedArg<a::Pattern>], Vec<agda_utils::Symbol>)> =
        vec![(Vec::new(), ps, names.to_vec())];
    while let Some((path, ps, names)) = work.pop() {
        let Some(qs) = args_at(ip, &path) else { continue };
        let mut local: Vec<Vec<usize>> = Vec::new();
        let mut nested: Vec<(Vec<usize>, &[NamedArg<a::Pattern>], Vec<agda_utils::Symbol>)> = Vec::new();
        let mut pi = 0usize;
        let mut lined_up = true;
        for (i, q) in qs.iter().enumerate() {
            let mut here = path.clone();
            here.push(i);
            match ps.get(pi) {
                None => {
                    // `transfers [] qs | all notVisible qs = map (setOrigin Inserted) qs
                    //                  | otherwise = __IMPOSSIBLE__`.
                    if !not_visible(&q.info.hiding) {
                        lined_up = false;
                        break;
                    }
                    local.push(here);
                }
                Some(p) if transfer_matching_args(p, q, names.get(i).copied()) => {
                    if p.info.origin == Origin::Inserted {
                        local.push(here.clone());
                    }
                    // `asView p`: through the user's as-patterns.
                    let mut up = &p.thing.thing;
                    while let a::Pattern::AsP(ap) = up {
                        up = &ap.pattern;
                    }
                    if let (a::Pattern::ConP(cp), Pattern::ConP(..)) = (up, &q.thing.thing) {
                        nested.push((here, &cp.args, Vec::new()));
                    }
                    pi += 1;
                }
                Some(_) => local.push(here),
            }
        }
        if !lined_up || pi < ps.len() {
            continue;
        }
        marks.extend(local);
        work.extend(nested);
    }
    for path in marks {
        if let Some(q) = arg_at_mut(ip, &path) {
            q.info.origin = Origin::Inserted;
        }
    }

    /// The argument list of the constructor pattern at `path` (the top
    /// list for the empty path).
    fn args_at<'p>(
        ip: &'p [NamedArg<DeBruijnPattern>],
        path: &[usize],
    ) -> Option<&'p [NamedArg<DeBruijnPattern>]> {
        let mut cur = ip;
        for &i in path {
            match &cur.get(i)?.thing.thing {
                Pattern::ConP(_, _, qs) => cur = qs,
                _ => return None,
            }
        }
        Some(cur)
    }

    fn arg_at_mut<'p>(
        ip: &'p mut [NamedArg<DeBruijnPattern>],
        path: &[usize],
    ) -> Option<&'p mut NamedArg<DeBruijnPattern>> {
        let (last, init) = path.split_last()?;
        let mut cur = ip;
        for &i in init {
            match &mut cur.get_mut(i)?.thing.thing {
                Pattern::ConP(_, _, qs) => cur = qs,
                _ => return None,
            }
        }
        cur.get_mut(*last)
    }
}

/// `matchingArgs` (`Rules/LHS.hs`), as `transfer_origins` uses it, with
/// `qname` the name an unnamed internal pattern would carry
/// (`fill_pattern_names`).
fn transfer_matching_args(
    p: &NamedArg<a::Pattern>,
    q: &NamedArg<DeBruijnPattern>,
    qname: Option<agda_utils::Symbol>,
) -> bool {
    if p.thing.thing.is_proj_p().is_some() {
        return matches!(q.thing.thing, Pattern::ProjP(..));
    }
    if visible(&p.info.hiding) && visible(&q.info.hiding) {
        return true;
    }
    if same_hiding(&p.info.hiding, &q.info.hiding) {
        match (&p.thing.name, &q.thing.name) {
            (None, _) => return true,
            (Some(x), Some(y)) => return x.thing.thing == y.thing.thing,
            (Some(x), None) => return qname.is_some_and(|n| n == x.thing.thing),
        }
    }
    false
}

/// All or nothing: if some absurd pattern is not a plain variable, or its
/// variable is not found in the patterns, nothing is marked, and the quoter
/// refuses an absurd clause with no marked pattern.
fn mark_absurd_origins(
    tc: &mut Tc<'_>,
    ip: &mut [NamedArg<DeBruijnPattern>],
    absurds: &[AbsurdPattern],
) {
    use crate::syntax_internal::{PatOrigin, PatternInfo};
    if absurds.is_empty() {
        return;
    }
    let Some(vars): Option<Vec<u32>> = absurds.iter().map(|a| a.var).collect() else {
        return;
    };
    // Find every `VarP` (at any depth) whose index is one of `vars`.
    let mut found: Vec<u32> = Vec::new();
    {
        let mut work: Vec<&DeBruijnPattern> = ip.iter().map(|p| &p.thing.thing).collect();
        while let Some(p) = work.pop() {
            match p {
                Pattern::VarP(_, x) if vars.contains(&x.index) => found.push(x.index),
                Pattern::ConP(_, _, qs) => work.extend(qs.iter().map(|q| &q.thing.thing)),
                _ => {}
            }
        }
    }
    if vars.iter().any(|v| found.iter().filter(|f| *f == v).count() != 1) {
        return;
    }
    let absurd = tc.st.terms.intern_pattern_info(PatternInfo {
        origin: PatOrigin::PatOAbsurd,
        as_names: Vec::new(),
    });
    let mut work: Vec<&mut DeBruijnPattern> = ip.iter_mut().map(|p| &mut p.thing.thing).collect();
    while let Some(p) = work.pop() {
        match p {
            Pattern::VarP(i, x) if vars.contains(&x.index) => *i = absurd,
            Pattern::ConP(_, _, qs) => work.extend(qs.iter_mut().map(|q| &mut q.thing.thing)),
            _ => {}
        }
    }
}

/// `computeLHSContext` plus `addContext`: enter the context of the pattern
/// variables, with their user names attached so that `A.Var` resolves.
///
/// `Tc::add_context_tele` alone is not enough: it does not touch
/// [`crate::rules::VarStack`], which is where the elaborator looks names up.
pub fn with_lhs_context<R>(
    tc: &mut Tc<'_>,
    r: &LHSResult,
    k: impl FnOnce(&mut Tc<'_>) -> R,
) -> R {
    // `installInheritedLets` (`Rules/Def.hs:724`), for a with-function's
    // clause:
    //
    // ```haskell
    // installInheritedLets k
    //   | WithFunction (_f, withSub, lets) <- withSubAndLets = do
    //     lets' <- traverse makeOpen $ applySubst (patSubst `composeS` withSub) lets
    //     locallyTC eLetBindings (lets' <>) k
    // ```
    //
    // The inherited lets (`ColdEnv::with_lets`) are values at the parent
    // clause's checkpoint and are read through the checkpoint made below
    // under `paramSub = patSub ∘ weakSub ∘ withSub`.  That is upstream's
    // `patSubst ∘ withSub` exactly when `weakSub` is the identity, i.e. when
    // the clause has no more patterns than the with-function's type has
    // arguments; otherwise the lets are not installed (a use is then a name
    // that does not resolve, refused as before).  They go *under* the
    // clause's pattern variables, as `envLetBindings` is consulted after the
    // context (`getVarInfo`).
    let inherited = match tc.env.cold.with_parent {
        Some((_, _, arity)) if tc.env.cold.with_lets.is_some() => {
            let num_pats = r
                .pats
                .iter()
                .take_while(|p| !matches!(p.thing.thing, Pattern::ProjP(..)))
                .count() as u32;
            if num_pats <= arity { tc.env.cold.with_lets.clone() } else { None }
        }
        _ => None,
    };
    // (The with-function's clauses are checked in the top context, so the
    // ambient stack is empty there; anything else keeps its own stack.)
    let inherited = if tc.env.vars.is_none() { inherited } else { None };
    let have_inherited = inherited.is_some();
    let bounds: Vec<crate::rules::VarEntry> = r
        .tel
        .entries
        .iter()
        .zip(r.var_names.iter())
        .map(|(e, nm)| {
            let info = tc.st.terms.dom(e.dom).info;
            crate::rules::VarEntry::Bound {
                name: nm.as_ref().map(|n| n.id),
                modality: tc.st.terms.arg_info(info).modality.clone(),
            }
        })
        .collect();
    let push_bounds = |base: Option<std::rc::Rc<crate::rules::VarStack>>| {
        let mut vs = base;
        for b in bounds.iter() {
            vs = Some(crate::rules::VarStack::push(&vs, b.clone()));
        }
        vs
    };
    // The clause's own variables alone, and on top of the inherited lets.
    let own_vs = push_bounds(tc.env.vars.clone());
    let vs = if have_inherited { push_bounds(inherited) } else { own_vs.clone() };
    let tel = r.tel.clone();
    // A with-function's clause (`ColdEnv::with_parent`):
    // `updateContext paramSub (const newCxt)` with
    //
    // ```haskell
    // patSub  = map (patternToTerm . namedArg) (reverse notProjPats) ++# EmptyS
    // weakSub = wkS (max 0 $ numPats - arity) idS
    // paramSub = patSub `composeS` weakSub `composeS` withSub
    // ```
    //
    // (`buildLHSSubstitutions`, `Rules/LHS.hs:680`), from the *parent
    // clause's* checkpoint, which `unsafeInTopContext` kept.  Without it the
    // with-function's clauses resolve the enclosing module's parameters from
    // the root, i.e. at the wrong indices.  Consumed here, as `flattened_lhs`.
    if let Some((parent, with_sub, arity)) = tc.env.cold.with_parent {
        let not_proj: Vec<crate::syntax_internal::DeBruijnPattern> = r
            .pats
            .iter()
            .map(|p| p.thing.thing.clone())
            .take_while(|p| !matches!(p, Pattern::ProjP(..)))
            .collect();
        let num_pats = not_proj.len() as u32;
        return tc.add_context_tele(&tel, |tc| {
            let mut us = Vec::with_capacity(not_proj.len());
            let mut ok = true;
            for p in not_proj.iter().rev() {
                match unify::pattern_to_term(tc, p) {
                    Ok(t) => us.push(t),
                    Err(_) => {
                        ok = false;
                        break;
                    }
                }
            }
            let cp = if ok {
                let pat_sub = crate::substitute::parallel_s(&mut tc.st.terms, &us);
                let weak = crate::substitute::wk_s(
                    &mut tc.st.terms,
                    num_pats.saturating_sub(arity),
                    crate::substitute::id_s(),
                );
                let ws = crate::substitute::compose_subst(&mut tc.st.terms, Tier::Scratch, weak, with_sub);
                let param_sub = crate::substitute::compose_subst(&mut tc.st.terms, Tier::Scratch, pat_sub, ws);
                Some(tc.st.new_checkpoint(parent, param_sub))
            } else {
                None
            };
            // Without the checkpoint an inherited let could not be read (and
            // an inherited `let instance` would refuse every instance goal),
            // so the stack is then the clause's own variables alone.
            let vs = if cp.is_none() && have_inherited { own_vs } else { vs };
            tc.scoped(
                |e| {
                    e.vars = vs;
                    let cold = std::rc::Rc::make_mut(&mut e.cold);
                    cold.with_parent = None;
                    cold.with_lets = None;
                    if let Some(cp) = cp {
                        e.current_checkpoint = cp;
                    }
                },
                k,
            )
        });
    }
    // A flattened pattern-lambda system (see `ColdEnv::flattened_lhs`):
    // `updateContext paramSub (const newCxt)` (`Rules/LHS.hs:827`), with
    // `paramSub` the clause's first `|Γ|` patterns as terms, from the
    // checkpoint Γ lives at.  Consumed here, so that nothing checked inside
    // the right-hand side sees it.
    let Some((outer, n)) = tc.env.cold.flattened_lhs else {
        // Upstream enters the split's result under a *fresh* checkpoint
        // (`updateContext paramSub (const newCxt)`, `Rules/LHS.hs:827`),
        // even when the clause binds nothing (`deg = ?`): a meta made in
        // one clause is not seen from another's checkpoint, so
        // `dropIdentitySubs` keeps its module-parameter arguments there
        // (`?1 (dir = dir) y`).  The other half of that step, Γ's origins
        // made `Inserted` (`Rules/LHS.hs:733`), is reproduced where it is
        // visible, in printing a blocked term
        // (`interaction::goals::blocked_const_doc`).
        let fresh = if tel.entries.is_empty() {
            let id = crate::substitute::id_s();
            Some(tc.st.new_checkpoint(tc.env.current_checkpoint, id))
        } else {
            None
        };
        return tc.scoped(
            |e| {
                if let Some(cp) = fresh {
                    e.current_checkpoint = cp;
                }
            },
            |tc| tc.add_context_tele(&tel, |tc| tc.scoped(|e| e.vars = vs, k)),
        );
    };
    let pats: Vec<crate::syntax_internal::DeBruijnPattern> = r
        .pats
        .iter()
        .take(n as usize)
        .map(|p| p.thing.thing.clone())
        .collect();
    tc.add_context_tele(&tel, |tc| {
        let sub = if pats.len() == n as usize {
            let mut us = Vec::with_capacity(pats.len());
            let mut ok = true;
            for p in pats.iter().rev() {
                match unify::pattern_to_term(tc, p) {
                    Ok(t) => us.push(t),
                    Err(_) => {
                        ok = false;
                        break;
                    }
                }
            }
            ok.then(|| crate::substitute::parallel_s(&mut tc.st.terms, &us))
        } else {
            None
        };
        let cp = sub.map(|s| tc.st.new_checkpoint(outer, s));
        tc.scoped(
            |e| {
                e.vars = vs;
                let cold = std::rc::Rc::make_mut(&mut e.cold);
                cold.flattened_lhs = None;
                cold.flattened_names = None;
                if let Some(cp) = cp {
                    e.current_checkpoint = cp;
                }
            },
            k,
        )
    })
}


/// `bindAsPatterns`: bring `x@p` bindings into scope.
///
/// Upstream deliberately does *not* do this around `checkLeftHandSide`'s
/// continuation (Agda issue #2303) — the caller does it around the right-hand
/// side.  Iterative, so a clause with many as-patterns does not nest closures.
pub fn bind_as_patterns<R>(
    tc: &mut Tc<'_>,
    asb: &[AsBinding],
    k: impl FnOnce(&mut Tc<'_>) -> R,
) -> R {
    let mut vs = tc.env.vars.clone();
    for b in asb {
        let value = tc.st.terms.promote(b.term);
        let ty = tc.st.terms.promote_ty(b.ty);
        vs = Some(crate::rules::VarStack::push(
            &vs,
            crate::rules::VarEntry::Let {
                name: b.name.id,
                value,
                ty,
                modality: b.modality.clone(),
                // `addLetBinding' NoAxiom Inserted x v a` with the binding's
                // own `Dom` (`Rules/LHS.hs:593`, #7819): an instance when the
                // domain is.  (Before #7819 it was `defaultArgInfo`, never an
                // instance, and `test/Succeed/Issue7392` lost its candidate.)
                instance: b.instance.then_some(tc.env.current_checkpoint),
                open_at: None,
                inserted: true,
            },
        ));
    }
    tc.scoped(|e| e.vars = vs, k)
}

/// `checkDotPattern`.
///
/// The `equalTerm` is the whole point: it is what stops a dot pattern from
/// being an unchecked assertion.  Agda 2.9.0 runs it under `applyDomToContext
/// dom` together with the `checkExpr`, for an irrelevant domain as well (the
/// `unless (isIrrelevant dom)` in today's `Rules/LHS.hs:406` is newer than
/// 2.9.0, which rejects `f : .(n : Nat) → Nat → Nat; f .(suc zero) zero = …`
/// with `[UnequalTerms]`, and needs the newer termination checker's #8699 fix
/// to stay sound: test/Fail/Issue8699IrrelevantIndex).  The domain's modality
/// is what lets the expression use the irrelevant pattern variables of an
/// irrelevant position.  All of it runs under `traceCall (CheckDotPattern e
/// v)` (`Rules/LHS.hs:397`), whose range is the expression's.
fn check_dot_pattern(tc: &mut Tc<'_>, d: &DotPattern) -> TCM<()> {
    let r = crate::monad::base::CallRange::of(agda_syntax::position::HasRange::range(&d.expr));
    crate::rules::term::hl_call(tc, &d.expr, |tc| {
        crate::error_pretty::dot_pattern_call(tc, &d.expr, d.term, r, |tc| check_dot_pattern_(tc, d))
    })
}

fn check_dot_pattern_(tc: &mut Tc<'_>, d: &DotPattern) -> TCM<()> {
    let ty = crate::rules::term::dom_type(tc, d.dom);
    // `applyDomToContext dom $ do u <- checkExpr e a; equalTerm a u v`
    crate::rules::modality::apply_dom_to_context(tc, d.dom, |tc| {
        let u = crate::rules::term::check_expr(tc, &d.expr, ty)?;
        crate::conversion::equal_term(tc, ty, u, d.term)
    })
}

/// `checkAbsurdPattern (Absurd r a) = ensureEmptyType r a`
/// (`Rules/LHS.hs:415`), via [`crate::empty`], the port of
/// `TypeChecking/Empty.hs`.
///
/// An absurd pattern accepted at an inhabited type is a proof of `⊥` from
/// nothing and no later pass catches it, so the only routes to "empty" are
/// upstream's two: a split on a fresh `_ : a` whose covering is empty (every
/// constructor refuted by the unifier), or an eta record with an empty field.
/// Every undecided answer is a refusal; see [`crate::empty`].

/* -------------------------------------------------------------------------- */
/* Building the internal clause                                               */
/* -------------------------------------------------------------------------- */

/// The `Clause` a checked left-hand side and a body make.
///
/// `Rules/Def.hs` owns this upstream; it is here because it is three lines and
/// because nothing else can build a well-formed `Clause` yet.
#[must_use]
pub fn clause_of(
    r: &LHSResult,
    body: Option<TermId>,
    range: agda_syntax::position::Range,
) -> crate::syntax_internal::Clause {
    crate::syntax_internal::Clause {
        lhs_range: range.clone(),
        full_range: range,
        tel: r.tel.clone(),
        named_pats: r.pats.clone().into_boxed_slice(),
        body,
        ty: Some(agda_syntax::common::Arg::new(
            agda_syntax::common::default_arg_info(),
            r.target,
        )),
        catchall: Default::default(),
        recursive: crate::syntax_internal::ClauseRecursive::MaybeRecursive,
        unreachable: None,
        ellipsis: Default::default(),
        where_module: None,
    }
}

/// The variable slot each pattern variable of `pats` occupies, for
/// `CxEntry`-shaped consumers.
#[must_use]
pub fn lhs_cx_entries(tel: &Telescope) -> Vec<CxEntry> {
    tel.entries
        .iter()
        .map(|e| CxEntry {
            name: e.name,
            dom: e.dom,
        })
        .collect()
}

/// `DBPatVar` with a given name, exported for the tests.
#[must_use]
pub fn db_pat_var(name: &str, index: u32) -> DBPatVar {
    DBPatVar {
        name: agda_utils::intern(name),
        index,
    }
}
