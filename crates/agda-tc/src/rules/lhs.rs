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
//! the source text; but §6.1 is emphatic that anything with a stack shape gets
//! an explicit one, and a `loop` costs nothing.
//!
//! # What is implemented, and what raises `NotImplemented`
//!
//! Handled: variable patterns, wildcards, constructor patterns (including
//! nested ones, via `updateProblemEqs`), literal patterns, dot patterns,
//! as-patterns, absurd patterns on visibly empty types, and implicit-argument
//! insertion.
//!
//! Every other pattern form raises [`TCErr::NotImplemented`], never falls
//! through:
//!
//! | form | why |
//! |---|---|
//! | `A.RecP` | needs `Rules/Record.hs`'s `getRecordConstructor` |
//! | `A.ProjP` (copattern) | needs `disambiguateProjection` and the rest type machinery |
//! | `A.EqualP` | cubical `Partial`; needs `splitPartial` |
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
//!   it wrongly is a proof of `⊥`.  [`ensure_empty_type`] accepts only a `data`
//!   type with *no constructors at all*; an indexed type whose constructors are
//!   all ruled out by the indices — which upstream accepts — is refused here.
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
//!   ones this file would raise, only `ShouldBePi` exists; the rest go through
//!   `generic_error` with upstream's message text, which is what the rest of the
//!   crate does.

pub mod unify;

use agda_syntax::abstract_syntax as a;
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
}

/// `DotPattern`: `.e` in a position that elaborated to `term`.
#[derive(Clone, Debug)]
pub struct DotPattern {
    pub expr: a::Expr,
    pub term: TermId,
    pub dom: DomId,
}

/// `AbsurdPattern`: `()` at a type that must be empty.
#[derive(Clone, Copy, Debug)]
pub struct AbsurdPattern {
    pub ty: Type,
}

/// `LHSState`.
///
/// `_lhsPartialSplit`, `_lhsIndexedSplit` and `_lhsMatchPrio` are omitted:
/// the first is cubical `Partial` splitting, the second feeds
/// `conSplitModalityCheck` and the third the non-compiled matcher's
/// `DontKnow`-vs-`No` arbitration — none of which is reachable from the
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
    /// `_lhsTarget`, without the `Arg`: the modality on it only ever differs
    /// from the default after an irrelevant *projection* pattern, and copatterns
    /// are not in this port.
    target: Type,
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
pub fn check_left_hand_side<R>(
    tc: &mut Tc<'_>,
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
    let st = check_lhs(tc, st)?;
    final_checks(tc, st, k)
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
        let Term::Pi(dom, cod) = tc.st.terms.term(head) else {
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

/// `insertImplicitPatternsT`.
///
/// Trailing `SIZELT` insertion (`insertImplicitSizeLtPatterns`) is not ported;
/// sized types are not in this wave.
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
    loop {
        let so_far = consumed.clone();
        let b = tc.add_context_tele(&so_far, |tc| crate::reduce::whnf(tc, t.term))?;
        let head = b.ignore();
        let Term::Pi(dom, cod) = tc.st.terms.term(head) else {
            break;
        };
        let info: ArgInfo = tc.st.terms.arg_info(tc.st.terms.dom(dom).info).clone();
        if visible(&info) {
            match it.peek() {
                None => break,
                Some(p) if visible(p) => out.push(it.next().expect("peeked")),
                // A hidden pattern against a visible domain: upstream's
                // `BadImplicits`.
                Some(_) => return wrong_hiding_in_lhs(tc),
            }
        } else {
            // `bareNameWithDefault "_" dom`, not the binder name: they differ
            // for `{_ = A : Set} → …`, where `f {A = p}` is upstream's
            // `NoSuchName` and hence `[WrongHidingInLHS]`.
            let label = crate::rules::application::dom_label(tc, dom, cod.name);
            let take = it.peek().is_some_and(|p| fits(p, label, &info));
            if take {
                out.push(it.next().expect("peeked"));
            } else {
                if it.peek().is_none() && exh.is_dont_expand_last() {
                    break;
                }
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
            }
            _ => {}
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
    } = st;
    let tel0c = tel0.clone();
    tc.add_context_tele(&tel0c, move |tc| {
        let ps = insert_implicit_patterns_t(
            tc,
            crate::rules::ExpandHidden::ExpandLast,
            rest,
            target,
        )?;
        // Upstream takes the prefix before the first projection pattern; a
        // projection pattern here is a copattern, which this port refuses.
        if let Some(p) = ps.first() {
            if matches!(&p.thing.thing, a::Pattern::ProjP(_)) {
                return Err(TCErr::NotImplemented("copattern (projection) left-hand side"));
            }
        }
        let m = ps.len();
        let (gamma, b) = pi_view(tc, m, target)?;
        let n = gamma.len();
        for (p, e) in ps.iter().zip(gamma.entries.iter()) {
            let info = tc.st.terms.arg_info(tc.st.terms.dom(e.dom).info).clone();
            if !same_hiding(p, &info) {
                return wrong_hiding_in_lhs(tc);
            }
        }
        let tel1 = use_names_from_pattern(tc, &ps[..n], &gamma);
        let (ps1, ps2) = ps.split_at(n);

        let mut tel = tel0;
        tel.entries.extend(tel1.entries.iter().copied());

        let qs1 = unify::tele_patterns(tc, &tel1);
        let doms = crate::telescope::flatten_tel(&mut tc.st.terms, Tier::Scratch, &tel1);
        let mut new_eqs = Vec::with_capacity(n);
        for (i, p) in ps1.iter().enumerate() {
            let v = tc.st.terms.var(Tier::Scratch, (n - 1 - i) as u32, &[]);
            new_eqs.push(ProblemEq {
                pat: p.thing.thing.clone(),
                term: v,
                dom: doms[i],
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
            a::Pattern::ProjP(_) => {
                return Err(TCErr::NotImplemented("projection pattern in an argument position"))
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
            _ => {
                let v = crate::reduce::whnf(tc, eq.term)?;
                let head = v.ignore();
                match tc.st.terms.term(head) {
                    Term::Con(c, _, es) => {
                        let es: Vec<Elim> = tc.st.terms.elims(Tier::of(head.raw()), es).to_vec();
                        let Some(vs) = crate::conversion::all_apply_elims(&es) else {
                            out.push(eq);
                            continue;
                        };
                        let a::Pattern::ConP(cp) = &eq.pat else {
                            // `A.RecP` upstream also decomposes here; records are
                            // not in this port, and a literal pattern against a
                            // constructor term stays put for `splitLit`.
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
                        let (ctel, _) = pi_view(tc, usize::MAX, cty)?;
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
    if ps.len() != vs.len() {
        // `Rules/LHS.hs:245`/`247`: both arms of `checkArgs`' length mismatch
        // are `WrongNumberOfConstructorArguments (conName c) _ _`, differing
        // only in the counts they print.  Was a `GenericError` with the counts
        // spelled into the text, which `agda-cli` will not tag; the three
        // goldens are `WrongNumberOfConstructorArguments`, `Issue1202` and
        // `Issue2935`.
        let q = tc.st.terms.con_head(c).name;
        return crate::rules::type_error(tc, TypeError::WrongNumberOfConstructorArguments(q));
    }
    for (p, (vi, _)) in ps.iter().zip(vs.iter()) {
        let info = tc.st.terms.arg_info(*vi).clone();
        if !same_hiding(p, &info) {
            return wrong_hiding_in_lhs(tc);
        }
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

/// `isDataOrRecordType`, restricted to `data`.
///
/// Returns the data type's name, its parameters and its indices.
pub(crate) fn is_data_type(
    tc: &mut Tc<'_>,
    a: Type,
) -> TCM<Option<(QNameId, Vec<TermId>, Vec<TermId>)>> {
    let b = crate::reduce::whnf(tc, a.term)?;
    let head = b.ignore();
    let Term::Def(d, es) = tc.st.terms.term(head) else {
        return Ok(None);
    };
    let es: Vec<Elim> = tc.st.terms.elims(Tier::of(head.raw()), es).to_vec();
    let Some(args) = crate::conversion::all_apply_elims(&es) else {
        return Ok(None);
    };
    let Some(def) = tc.st.def_id(d).and_then(|i| tc.st.definition(i)) else {
        return Ok(None);
    };
    let Defn::Datatype(dd) = &def.the_def else {
        return Ok(None);
    };
    let n = (dd.n_pars as usize).min(args.len());
    let pars: Vec<TermId> = args[..n].iter().map(|(_, u)| *u).collect();
    let ixs: Vec<TermId> = args[n..].iter().map(|(_, u)| *u).collect();
    Ok(Some((d, pars, ixs)))
}

/// `getFullyAppliedConType`: the data type, its parameters, and the
/// constructor's type applied to them.
///
/// Also used by the unifier's `Injectivity` step, which needs the argument
/// telescope to give the decomposed equations their types — without which
/// `Solution` cannot fire on them.
pub(crate) fn fully_applied_con_type(
    tc: &mut Tc<'_>,
    c: crate::syntax_internal::ConHeadId,
    a: Type,
) -> TCM<Option<(QNameId, Vec<TermId>, Type)>> {
    let Some((d, pars, _)) = is_data_type(tc, a)? else {
        return Ok(None);
    };
    let cname = tc.st.terms.con_head(c).name;
    let Some(cdef) = tc.st.def_id(cname).and_then(|i| tc.st.definition(i)) else {
        return Ok(None);
    };
    let Defn::Constructor(cd) = &cdef.the_def else {
        return Ok(None);
    };
    if cd.data_name != d {
        return Ok(None);
    }
    let cty = cdef.ty.get();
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
fn disambiguate_constructor(
    tc: &mut Tc<'_>,
    amb: &a::name::AmbiguousQName,
    d: QNameId,
    pars: &[TermId],
) -> TCM<(crate::syntax_internal::ConHeadId, Type)> {
    let mut hits: Vec<(crate::syntax_internal::ConHeadId, Type)> = Vec::new();
    // `tryCon` discards a candidate for one reason upstream — it is not a
    // constructor of `d`, which is `wrongDatatype` — and for three more here
    // that are gaps in *this* port rather than anything the user did: the name
    // has no `Definition` in the signature (see `TypeError::NoSuchName`), its
    // `Defn` is not a `Constructor`, or `piApply` could not instantiate its
    // type.  Reporting `ConstructorPatternInWrongDatatype` for one of those
    // would be a confident wrong answer, so the two are counted apart and only
    // an all-`wrongDatatype` rejection gets upstream's constructor.
    let mut wrong_datatype: Option<QNameId> = None;
    let mut gap = false;
    for q in amb.get_ambiguous().iter() {
        let qid = tc.st.terms.intern_qname(q.clone());
        let Some(def) = tc.st.def_id(qid).and_then(|i| tc.st.definition(i)) else {
            gap = true;
            continue;
        };
        let Defn::Constructor(cd) = &def.the_def else {
            gap = true;
            continue;
        };
        if cd.data_name != d {
            wrong_datatype.get_or_insert(qid);
            continue;
        }
        let ch = cd.src_con;
        let cty = def.ty.get();
        let Some(b) = crate::telescope::pi_apply(&mut tc.st.terms, Tier::Scratch, cty, pars) else {
            gap = true;
            continue;
        };
        if !hits.iter().any(|(h, _)| *h == ch) {
            hits.push((ch, b));
        }
    }
    match hits.len() {
        1 => Ok(hits.pop().expect("checked length")),
        // `Rules/LHS.hs:1968`'s `wrongDatatype c d`.  The golden for
        // `test/Fail/ShouldBeApplicationOf` is
        // `[ConstructorPatternInWrongDatatype]`, "two is not a constructor of
        // the datatype One".
        0 if !gap && wrong_datatype.is_some() => {
            let c = wrong_datatype.expect("checked is_some");
            crate::rules::type_error(tc, TypeError::ConstructorPatternInWrongDatatype(c, d))
        }
        0 => {
            let name = amb.head_amb_q().to_string();
            let dn = tc.st.terms.qname(d).to_string();
            crate::rules::generic_error(
                tc,
                format!("The constructor {name} does not construct an element of {dn}"),
            )
        }
        _ => Err(TCErr::NotImplemented(
            "ambiguous constructor pattern (needs disambiguateConstructor's type check)",
        )),
    }
}

/* -------------------------------------------------------------------------- */
/* The split loop                                                             */
/* -------------------------------------------------------------------------- */

/// `checkLHS`.  A `loop`, not recursion: see the module documentation.
fn check_lhs(tc: &mut Tc<'_>, mut st: LHSState) -> TCM<LHSState> {
    // One iteration per split, and a split always removes one non-variable
    // pattern, so the bound is the number of constructor/literal patterns
    // written.  The counter is belt and braces against a bug turning into a
    // hang.
    let mut fuel: u32 = 100_000;
    loop {
        if is_solved(&st) {
            return Ok(st);
        }
        fuel = fuel.checked_sub(1).unwrap_or(0);
        if fuel == 0 {
            return Err(TCErr::NotImplemented("left-hand side split did not terminate"));
        }
        let candidates: Vec<usize> = (0..st.eqs.len())
            .filter(|k| needs_split(&st.eqs[*k].pat))
            .collect();
        if candidates.is_empty() {
            // `trySplitRest`: the remaining patterns are projections, or the
            // target is not a function type.
            return if st.rest.is_empty() {
                crate::monad::base::impossible()
            } else {
                Err(TCErr::NotImplemented(
                    "left-hand side pattern that eliminates a non-function type",
                ))
            };
        }
        let mut first_err: Option<TCErr> = None;
        let mut next: Option<LHSState> = None;
        for k in candidates {
            match try_soft(tc, |tc| split_arg(tc, &st, k)) {
                Ok(s) => {
                    next = Some(s);
                    break;
                }
                Err(e) => {
                    // A `NotImplemented` must not be masked by a later soft
                    // failure: it is the honest answer.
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
            Some(s) => st = update_lhs_state(tc, s)?,
            None => return Err(first_err.expect("candidates is non-empty")),
        }
    }
}

/// `splitArg`.
fn split_arg(tc: &mut Tc<'_>, st: &LHSState, k: usize) -> TCM<LHSState> {
    let eq = st.eqs[k].clone();
    // "in order to split, v must be a variable."
    let tel = st.tel.clone();
    let i = tc.add_context_tele(&tel, |tc| is_var(tc, eq.term))?;
    let Some(i) = i else {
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
            split_lit(tc, st, &delta1, dom, &delta2, &lit)
        }
        a::Pattern::ConP(cp) => {
            let amb = cp.name.clone();
            split_con(tc, st, &delta1, dom, &delta2, &amb)
        }
        a::Pattern::RecP(_) => Err(TCErr::NotImplemented(
            "record pattern (needs Rules/Record.hs's getRecordConstructor)",
        )),
        a::Pattern::EqualP(_) => Err(TCErr::NotImplemented("cubical Partial pattern (splitPartial)")),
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
    match tc.st.terms.term(head) {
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
    let lp = Pattern::LitP(PatternInfoId(0), lid);
    let rho3 = PatSubst::cons(lp, PatSubst::Id);
    rebuild(tc, st, delta1.clone(), delta2, rho3)
}

/// `splitCon`.
fn split_con(
    tc: &mut Tc<'_>,
    st: &LHSState,
    delta1: &Telescope,
    dom: DomId,
    delta2: &Telescope,
    amb: &a::name::AmbiguousQName,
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

    let (d, pars, ixs) = {
        let r = tc.add_context_tele(&d1, |tc| is_data_type(tc, a))?;
        match r {
            Some(x) => x,
            None => {
                return Err(TCErr::NotImplemented(
                    "constructor pattern at a non-`data` type (record, or an unchecked signature)",
                ))
            }
        }
    };

    // "The constructor should construct an element of this datatype."
    let (c, b) = tc.add_context_tele(&d1, |tc| disambiguate_constructor(tc, amb, d, &pars))?;

    // `checkSortOfSplitVar`, conservatively.
    //
    // Upstream decides case by case whether splitting a `Prop`-sorted variable
    // is allowed (it is, for a single-constructor type, or when the target is
    // itself in `Prop`).  Getting that wrong is a proof of large elimination
    // from a proposition, so the port refuses the whole class rather than
    // approximate it.
    let asort = crate::conversion::sorts::reduce_sort(tc, a.sort)?.ignore();
    if tc.st.terms.sort(asort).is_prop() {
        return Err(TCErr::NotImplemented(
            "splitting a Prop-sorted variable (needs checkSortOfSplitVar)",
        ));
    }

    // "The type of the constructor will end in an application of the datatype."
    let (gamma, ctarget) = tc.add_context_tele(&d1, |tc| pi_view(tc, usize::MAX, b))?;
    // "Andreas 2010-09-07 propagate relevance info to new vars /
    //  Andreas 2018-10-17 propagate modality": the variables a split binds are
    // no more usable than the thing that was split on.  Skipping this would let
    // a match on an erased or irrelevant argument hand out unrestricted
    // variables, which is a wrong accept with no symptom.
    let gamma = compose_modality_onto(tc, &info, &gamma);
    let ng = gamma.len() as u32;
    let cixs: Vec<TermId> = {
        let bt = tc.add_context_tele(&d1, |tc| {
            tc.add_context_tele(&gamma, |tc| crate::reduce::whnf(tc, ctarget.term))
        })?;
        let head = bt.ignore();
        let Term::Def(d2, es) = tc.st.terms.term(head) else {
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
            .map(|(_, u)| *u)
            .collect()
    };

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

    // See `unify::has_forced_arguments`: the unifier's `Solution` step assumes
    // there are none.
    if unify::has_forced_arguments(tc, c) {
        return Err(TCErr::NotImplemented(
            "splitting on a constructor with forced arguments (needs patternBindingForcedVars)",
        ));
    }

    match unify::unify_indices(tc, &delta1_gamma, da, &cixs, &ixs2)? {
        UnifyResult::NoUnify => {
            let name = tc.st.terms.qname(tc.st.terms.con_head(c).name).to_string();
            crate::rules::generic_error(
                tc,
                format!("The constructor {name} cannot construct an element of this type"),
            )
        }
        UnifyResult::Blocked(bl) => crate::monad::base::pattern_violation(bl),
        UnifyResult::Stuck(why) => Err(TCErr::NotImplemented(why)),
        UnifyResult::Unifies {
            tel: delta1p,
            sigma: rho0,
        } => {
            // `let (rho1, rho2) = splitS (size gamma) rho0`.  Only `rho1` is
            // used; upstream's `rho2` goes straight to the debug printer.
            // `Δ₁' ⊢ ρ₁ : Δ₁`.
            let rho1 = PatSubst::drop(ng, rho0.clone())?;
            // "Andreas, 2010-09-09, save the type.  It is relative to Δ₁, but
            //  it should be relative to Δ₁'."
            let aprime = rho1.apply_type(tc, a)?;
            let cpi = unify::con_pattern_info(
                false,
                Some(agda_syntax::common::Arg::new(info.clone(), aprime)),
            );
            // `ConP c cpi $ applySubst rho0 (telePatterns gamma)`.  With
            // `Solution` in play `rho0` is no longer the identity: the
            // constructor's own arguments are the ones the refinement acted on,
            // so a solved index becomes a dot pattern here.
            let args = unify::tele_patterns(tc, &gamma);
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
                    }),
                }
            }
            a::Pattern::WildP(_) => {}
            a::Pattern::AsP(q) => {
                out.as_bindings.push(AsBinding {
                    name: q.name.un_bind().clone(),
                    term: eq.term,
                    ty,
                    modality: info.modality.clone(),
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
            a::Pattern::AbsurdP(_) => out.absurds.push(AbsurdPattern { ty }),
            // `otherPatterns` is `__IMPOSSIBLE__` upstream, because the loop
            // has already refused everything else.
            _ => return crate::monad::base::impossible(),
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
                    crate::conversion::equal_type(tc, ty, b)?;
                    crate::conversion::equal_term(tc, ty, eq.term, v)?;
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
        let mut here: Vec<&agda_syntax::common::Arg<a::name::Name>> = vars
            .iter()
            .filter(|(k, _)| *k == i)
            .map(|(_, x)| x)
            .collect();
        if here.is_empty() {
            names.push(None);
            continue;
        }
        let first = here.remove(0).thing.clone();
        for y in here {
            let v = tc.st.terms.var(Tier::Scratch, i, &[]);
            let ty = crate::rules::term::dom_type(tc, doms[j]);
            extra.push(AsBinding {
                name: y.thing.clone(),
                term: v,
                ty,
                modality: y.info.modality.clone(),
            });
        }
        names.push(Some(first));
    }
    (names, extra)
}

/// Give the internal patterns the user's names, so that goal displays and
/// `--interaction` show `suc n` rather than `suc _`.
fn rename_pattern_vars(p: &mut DeBruijnPattern, names: &[Option<a::name::Name>]) {
    let n = names.len();
    match p {
        Pattern::VarP(_, x) | Pattern::IApplyP(_, _, _, x) => {
            let j = n.checked_sub(x.index as usize + 1);
            if let Some(Some(nm)) = j.and_then(|j| names.get(j)) {
                x.name = agda_utils::intern(&nm.to_arg_name());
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

/// `finalChecks`.
fn final_checks<R>(
    tc: &mut Tc<'_>,
    st: LHSState,
    k: impl FnOnce(&mut Tc<'_>, &LHSResult) -> TCM<R>,
) -> TCM<R> {
    if !st.rest.is_empty() {
        return crate::monad::base::impossible();
    }
    let delta = st.tel.clone();
    let (mut names, mut asb, dots, absurds, mut ip) = tc.add_context_tele(&delta, |tc| {
        let eqs = check_pattern_linearity(tc, st.eqs)?;
        let lo = get_leftover_patterns(tc, &eqs)?;
        let (names, extra) = get_user_variable_names(tc, &delta, &lo.vars);
        let mut asb = lo.as_bindings;
        asb.extend(extra);
        Ok::<_, TCErr>((names, asb, lo.dots, lo.absurds, st.ip))
    })?;
    for q in ip.iter_mut() {
        rename_pattern_vars(&mut q.thing.thing, &names);
    }
    let mut tel = delta;
    for (e, nm) in tel.entries.iter_mut().zip(names.iter()) {
        if let Some(nm) = nm {
            e.name = agda_utils::intern(&nm.to_arg_name());
        }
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
    };
    with_lhs_context(tc, &result, |tc| {
        for d in &dots {
            check_dot_pattern(tc, d)?;
        }
        for x in &absurds {
            ensure_empty_type(tc, x.ty)?;
        }
        k(tc, &result)
    })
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
    let mut vs = tc.env.vars.clone();
    for (e, nm) in r.tel.entries.iter().zip(r.var_names.iter()) {
        let modality = {
            let info = tc.st.terms.dom(e.dom).info;
            tc.st.terms.arg_info(info).modality.clone()
        };
        vs = Some(crate::rules::VarStack::push(
            &vs,
            crate::rules::VarEntry::Bound {
                name: nm.as_ref().map(|n| n.id),
                modality,
            },
        ));
    }
    let tel = r.tel.clone();
    tc.add_context_tele(&tel, |tc| tc.scoped(|e| e.vars = vs, k))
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
            },
        ));
    }
    tc.scoped(|e| e.vars = vs, k)
}

/// `checkDotPattern`.
///
/// The `equalTerm` is the whole point: it is what stops a dot pattern from
/// being an unchecked assertion.  Upstream skips it for an irrelevant domain,
/// and so do we.
fn check_dot_pattern(tc: &mut Tc<'_>, d: &DotPattern) -> TCM<()> {
    let ty = crate::rules::term::dom_type(tc, d.dom);
    let info = tc.st.terms.arg_info(tc.st.terms.dom(d.dom).info).clone();
    let u = crate::rules::term::check_expr(tc, &d.expr, ty)?;
    if agda_syntax::common::is_irrelevant(&info) {
        return Ok(());
    }
    crate::conversion::equal_term(tc, ty, u, d.term)
}

/// `ensureEmptyType`, conservatively.
///
/// Upstream runs the coverage checker's `isEmptyType`, which asks the unifier
/// whether *every* constructor is ruled out by the indices.  With the unifier
/// in [`unify`] that question cannot be answered, so the only type accepted
/// here is a `data` type with no constructors at all.
///
/// **This is the sound direction and it must stay that way.** An absurd pattern
/// accepted at an inhabited type is a proof of `⊥` from nothing, and there is
/// no later pass that would catch it.
fn ensure_empty_type(tc: &mut Tc<'_>, ty: Type) -> TCM<()> {
    let b = crate::reduce::whnf(tc, ty.term)?;
    let head = b.ignore();
    let Term::Def(d, _) = tc.st.terms.term(head) else {
        return Err(TCErr::NotImplemented(
            "absurd pattern at a type that is not a datatype application",
        ));
    };
    let Some(def) = tc.st.def_id(d).and_then(|i| tc.st.definition(i)) else {
        return Err(TCErr::NotImplemented("absurd pattern at an unchecked type"));
    };
    let Defn::Datatype(dd) = &def.the_def else {
        return Err(TCErr::NotImplemented("absurd pattern at a non-`data` type"));
    };
    if dd.cons.is_empty() {
        Ok(())
    } else {
        Err(TCErr::NotImplemented(
            "absurd pattern at a type with constructors (needs the unifier's isEmptyType)",
        ))
    }
}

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
