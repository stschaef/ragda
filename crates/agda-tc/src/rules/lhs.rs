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
//! as-patterns, absurd patterns on visibly empty types, implicit-argument
//! insertion, **projection (copattern) patterns** via [`split_rest`], and
//! **cubical face-constraint patterns** (`(i = i0)`) via [`partial`].
//!
//! Every other pattern form raises [`TCErr::NotImplemented`], never falls
//! through:
//!
//! | form | why |
//! |---|---|
//! | `A.RecP` | needs `Rules/Record.hs`'s `getRecordConstructor` |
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
    /// `_lhsTarget`, without the `Arg`.
    ///
    /// # Deviation from the Haskell original: no `Arg` on the target
    ///
    /// Upstream's `_lhsTarget :: Arg Type` carries an `ArgInfo` whose modality
    /// is the *last projection's* field decoration.  It has exactly two
    /// readers upstream: `splitRest`'s `m = getModality target'`, which
    /// resurrects irrelevant pattern variables, and `Rules/Def.hs`'s
    /// `clauseType = Just $ lhsBodyType lhsResult`.
    ///
    /// The first is done *eagerly*, inside [`split_rest`], out of the very
    /// projection being split on — the same value, one step earlier — so
    /// nothing has to be carried between iterations for it.  The second has no
    /// reader in this port: nothing reads the `ArgInfo` of a
    /// [`Clause::ty`](crate::syntax_internal::Clause::ty).  Carrying the field
    /// anyway would be a field with no reader, which is the shape
    /// `PORTING.md` forbids.
    target: Type,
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
/// caller, so the name is not optional here.
pub fn check_left_hand_side<R>(
    tc: &mut Tc<'_>,
    f: QNameId,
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
    let st = check_lhs(tc, f, st)?;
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
            psplit: Vec::new(),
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
        // `reduce a >>= piOrPath`: a path type is read as `(i : I) → A i`
        // and insertion continues past it.  Its interval domain is visible,
        // so a visible pattern fills it and a hidden one is `BadImplicits`.
        if let Some(((idom, icod), _)) = crate::telescope::path_view_as_pi_whnf(
            tc,
            Type {
                sort: t.sort,
                term: head,
            },
        ) {
            match it.peek() {
                None => break,
                Some(p) if visible(p) => out.push(it.next().expect("peeked")),
                Some(_) => return wrong_hiding_in_lhs(tc),
            }
            consumed.extend(icod.name, idom);
            t = icod.body;
            continue;
        }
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
        psplit,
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
        // `(TelV gamma b, boundary) <- telViewUpToPathBoundary' m $ unArg a`:
        // a path type in the target is read as `(i : I) → A i`, and the
        // endpoints it imposes on `i` come back as `boundary`, which
        // `telePatterns` below turns into `IApplyP` patterns.  Stopping at the
        // path instead (this port's old `pi_view`) left the interval pattern
        // in `rest` with nowhere to go.
        let (gamma, b, boundary) =
            crate::telescope::tel_view_up_to_path_boundary_(tc, Some(m), target)?;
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

        // `qs1 = telePatterns tel1 boundary`.
        let qs1 = crate::telescope::tele_patterns(&tc.st.terms, &tel1, &boundary);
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
            psplit,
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
                        })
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
                // Only for a *constructor* pattern.  Upstream converts uniformly
                // because `expandLitPattern` has already rewritten every `Nat`
                // literal pattern into constructor form before this point; this
                // port defers that expansion to `split_arg`, so an `A.LitP` can
                // still be here, and converting its term would turn
                // `LitP 0 = 0` -- which the `Lit` arm below discharges -- into
                // `LitP 0 = zero`, which nothing decomposes (it lost
                // `test/Succeed/Issue26` and five more, measured).
                let v = crate::reduce::whnf(tc, eq.term)?;
                let head = if matches!(eq.pat, a::Pattern::ConP(_)) {
                    crate::monad::builtin::constructor_form(tc, v.ignore())
                } else {
                    v.ignore()
                };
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
/// `checkSortOfSplitVar` reads it in place of the sort recorded on `a`.  The one
/// caller here ([`split_con`]) refuses every `Prop`-sorted split outright, on
/// `a`'s own sort, so the finer sort is not consulted; the note is here so that
/// whoever ports `checkSortOfSplitVar` properly knows it is missing rather than
/// deliberate.
pub(crate) fn is_data_or_record_type(
    tc: &mut Tc<'_>,
    a: Type,
) -> TCM<Option<(DataOrRecord, QNameId, Vec<TermId>, Vec<TermId>)>> {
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
    match &def.the_def {
        Defn::Datatype(dd) => {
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

/// Is `d` the name `BUILTIN INTERVAL` is bound to?  `isInterval`
/// (`TypeChecking/Primitive/Base.hs`) on a type already known to be `Def d _`.
fn is_interval_name(tc: &Tc<'_>, d: QNameId) -> bool {
    crate::monad::builtin::get_builtin_name(tc.st, agda_syntax::builtin::BuiltinId::BuiltinInterval)
        == Some(d)
}

/// The rows of `isDataOrRecordType` (`Rules/LHS.hs:1667`) that end in
/// `hardTypeError =<< notData` and whose verdict does not depend on this
/// build's evaluator being complete:
///
/// | whnf of the type | upstream |
/// |---|---|
/// | `Pi{}`, `Sort{}` | `hardTypeError =<< notData` |
/// | `Def d _`, `d` an `Axiom` | `hardTypeError =<< notData` |
/// | `Def d _`, `d` a `Primitive`/`PrimitiveSort` | `hardTypeError =<< notData` |
///
/// [`check_lhs`] collects every non-`NotImplemented` failure and reports the
/// first only when no other split succeeds.  For these rows that is the same
/// verdict as upstream's immediate throw, because each type is rigid under
/// every substitution a later split could apply: retrying after another split
/// fails the same way.
///
/// # Deviation from the Haskell original
///
/// * **`Var{}` (`softTypeError =<< notData`) is not ported, and that was
///   measured.**  It was, briefly, and `test/Fail/Issue2964` went from exit
///   86 to **exit 0** -- a wrong accept.  The soft error lets the checker try
///   the `refl` split first, which instantiates `A := Bool`, and the clauses
///   then check; upstream rejects the file anyway, because *its* split tree
///   splits `x` before `refl`, so the equation `test .fun Bool false x refl =
///   false` is not definitional.  The fault is in this port's split order for
///   copattern clauses, not in this row, but porting the row is what exposes
///   it, so the row waits for that fix.  `test/Fail/IlltypedPattern` is the
///   one case it would score.
/// * Upstream's `Function{}` row (issue #2997: a `Def` that does not reduce)
///   and its `StuckOn`/`AbsurdMatch`/`MissingClauses` rows are left out: each
///   says "this did not reduce", and whether a term reduces depends on this
///   build's evaluator being complete, so porting them would turn an evaluator
///   gap into a confident rejection of a file `agda` accepts.
///
/// Everything left out keeps the `NotImplemented` refusal, which is never a
/// wrong answer.
fn not_data_by_shape(tc: &mut Tc<'_>, a: Type) -> TCM<bool> {
    let b = crate::reduce::whnf(tc, a.term)?;
    // `ifBlocked a0 blocked $ \case ReallyNotBlocked -> …`: every other
    // `NotBlocked` reason (`StuckOn`, `AbsurdMatch`, `MissingClauses`) is a
    // different row upstream, and a blocked type is the soft `BlockedType`.
    if !matches!(
        b,
        crate::syntax_internal::Blocked::NotBlocked(
            crate::syntax_internal::NotBlocked::ReallyNotBlocked,
            _
        )
    ) {
        return Ok(false);
    }
    let head = b.ignore();
    Ok(match tc.st.terms.term(head) {
        Term::Pi(..) | Term::Sort(_) => true,
        Term::Def(d, _) => match tc.st.def_id(d).and_then(|i| tc.st.definition(i)) {
            Some(def) => matches!(def.the_def, Defn::Axiom { .. } | Defn::Primitive(_)),
            None => false,
        },
        _ => false,
    })
}

/// `isDataOrRecordType`, restricted to `data`.
///
/// Returns the data type's name, its parameters and its indices.
///
/// The restriction is not an oversight.  Its one remaining caller is the
/// unifier's `con_arg_types`, which is the gate on the `Injectivity` step and
/// wants "a `data` family with no indices"; it reads the `ixs` this returns and
/// bails unless they are empty, so a record — which has no indices at all —
/// would otherwise sail through a gate meant to keep the K rule out.
/// [`split_con`] and [`fully_applied_con_type`] use [`is_data_or_record_type`]
/// instead, and because `con_arg_types` runs *this* check first and only then
/// calls [`fully_applied_con_type`], widening the latter left the unifier
/// untouched.
pub(crate) fn is_data_type(
    tc: &mut Tc<'_>,
    a: Type,
) -> TCM<Option<(QNameId, Vec<TermId>, Vec<TermId>)>> {
    match is_data_or_record_type(tc, a)? {
        Some((DataOrRecord::IsData, d, pars, ixs)) => Ok(Some((d, pars, ixs))),
        _ => Ok(None),
    }
}

/// `getFullyAppliedConType` (`Datatypes.hs:101`): the data **or record** type,
/// its parameters, and the constructor's type applied to them.
///
/// Also used by the unifier's `Injectivity` step, which needs the argument
/// telescope to give the decomposed equations their types — without which
/// `Solution` cannot fire on them.
///
/// # Records
///
/// Upstream does not go through `isDataOrRecordType` at all: it reads
/// `conData`/`conPars` off the *constructor* and matches `Def d es | d == cdata`,
/// which is uniform in data and record.  This port keeps its own shape — ask
/// the type what it is, then check the constructor belongs to it — and the two
/// agree on both, because [`is_data_or_record_type`] takes a record's
/// parameters to be **all** its arguments, which is what `take conPars es` comes
/// to for a fully applied record.
///
/// Restricting this to `data` was not a decision: it was the reason
/// `updateProblemEqs` silently declined to decompose a record constructor
/// equation, which left the equation needing a split, which reached `splitArg`
/// with an already-eta-expanded term and failed there on "cannot pattern match
/// on a non-variable" — one step downstream of the real gap, and with a message
/// naming neither records nor the decomposition.
pub(crate) fn fully_applied_con_type(
    tc: &mut Tc<'_>,
    c: crate::syntax_internal::ConHeadId,
    a: Type,
) -> TCM<Option<(QNameId, Vec<TermId>, Type)>> {
    let Some((_, d, pars, _)) = is_data_or_record_type(tc, a)? else {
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
fn check_lhs(tc: &mut Tc<'_>, f: QNameId, mut st: LHSState) -> TCM<LHSState> {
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
            match try_soft(tc, |tc| split_rest(tc, f, &st, &p)) {
                Ok(s) => next = Some(s),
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
            Some(s) => st = update_lhs_state(tc, s)?,
            None => return Err(first_err.expect("some attempt failed")),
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
            split_lit(tc, st, &delta1, dom, &delta2, &lit)
        }
        a::Pattern::ConP(cp) => {
            let amb = cp.name.clone();
            split_con(tc, st, &delta1, dom, &delta2, &amb)
        }
        a::Pattern::RecP(_) => Err(TCErr::NotImplemented(
            "record pattern (needs Rules/Record.hs's getRecordConstructor)",
        )),
        // `p@(A.EqualP _ ts) -> notRecPat $ splitPartial delta1 dom adelta2 ts`.
        a::Pattern::EqualP(p) => {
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
            // `patternToElim (Arg ai (IApplyP o t u x)) = IApply t u $ var $ dbPatVarIndex x`:
            // an interval copattern *is* a path application, and the
            // endpoints are what let `f … i0` reduce to the path's left
            // endpoint before `f` is unfolded — which is exactly what
            // `checkIApplyConfluence` compares the clause body against.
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
/// # Why this is a refusal and not the two errors
///
/// Both verdicts are **rejections** either way, so the direction is safe; what
/// is not established is the *wording*.  `TypeError` has no `SplitOnCoinductive`
/// or `SplitOnNonEtaRecord` constructor yet, and adding one is a claim about
/// every `Fail` golden it would then answer — the standard in this tree is
/// per-constructor evidence, and an earlier pass refused four of five error
/// constructors it was asked to add after measuring what they would falsely
/// reject.  A refusal (86) rejects the same programs and claims nothing about
/// the message, so it is what this does until the goldens are measured.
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
        return Err(TCErr::NotImplemented(
            "matching on a coinductive record's constructor (upstream reports \
             SplitOnCoinductive; this build has no such error constructor and \
             rejects without naming it)",
        ));
    }
    if !pattern_matching_allowed(rd) {
        return Err(TCErr::NotImplemented(
            "matching on the constructor of a no-eta record that was not \
             declared `pattern` (upstream reports SplitOnNonEtaRecord; this \
             build has no such error constructor and rejects without naming it)",
        ));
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
    let Term::Def(_, _) = tc.st.terms.term(a) else {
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
) -> TCM<(QNameId, Type, ArgInfo, ArgInfo)> {
    // `wrongProj Nothing d` (`Rules/LHS.hs:1816`), upstream's own verdict that
    // this candidate cannot eliminate the target.
    //
    // # Only one of upstream's five `wrongProj` arms is named
    //
    // Upstream reaches `wrongProj` five ways in `tryProj`, and only the last —
    // "`d` is not a field of *this* record" — is named here.  The other four
    // all turn on the same question, *is `d0` a proper projection at all*, and
    // this port is known to answer that question wrongly: `monad/signature.rs`'s
    // `copy_def` deliberately does not take upstream's `size ts' == n`/`isVar0`
    // disjunct (its own comment cites **issue #1413**), so a projection copied
    // by `open R {{...}}` comes out of the signature as an ordinary function.
    //
    // That is not a guess.  A first-blocker census over all 1849 `test/Fail`
    // cases with every arm probed separately put six of them on the
    // `funProjection = Left` arm, and their goldens are
    // `[CannotEliminateWithPattern]` (`Issue3289`, `Issue3289a`),
    // `[WrongHidingInProjection]` (`Issue1413` — the same issue `copy_def`
    // cites), `[TerminationIssue]` (`CopatternNonterminating`),
    // `[UnsolvedConstraints]` (`InstanceErrorMessageMultiple`) and
    // `[CannotEliminateWithProjection]` (`InstantiatedRecordModuleNoCopattern`)
    // — one agreement in six.  The remaining three arms had no case at all, so
    // there is nothing to vet them with either.  They stay `NotImplemented`,
    // which is exit 86 and claims nothing, until `copy_def` is whole.
    const NOT_A_PROJECTION: &str = "a projection candidate this port cannot \
        classify: monad::signature::copy_def drops upstream's isVar0 disjunct \
        (issue #1413), so `open R {{...}}` copies lose their projection-ness \
        and `wrongProj` here would name the wrong error";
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
        let Defn::Function(fd) = &def.the_def else {
            return Err(TCErr::NotImplemented(NOT_A_PROJECTION));
        };
        let Some(p) = fd.projection.clone() else {
            return Err(TCErr::NotImplemented(NOT_A_PROJECTION));
        };
        (def.ty.get(), p)
    };
    // `qr <- maybe (wrongProj Nothing d) return $ projProper proj` and
    // `let d = projOrig proj`.  This port folds both into `Projection::orig`:
    // `Some` *is* `projProper = Just{}`, and the record type `projProper`
    // carries is `Projection::from_type` (see `monad/signature.rs`'s
    // `childToParent`, which reads it that way).
    let Some(d) = proj.orig else {
        return Err(TCErr::NotImplemented(NOT_A_PROJECTION));
    };
    let qr = proj.from_type;
    // "If projIndex==0, then the projection is already applied to the record
    // value (like in `open R r`), and then it is no longer a projection but a
    // record field": `when (null $ projLams proj) $ wrongProj Nothing d`.
    //
    // Unreachable in this port as it stands, and for the same reason: an index
    // of 0 is exactly what upstream's `isVar0` disjunct produces and `copy_def`
    // does not.  The guard is kept because it is upstream's, not because
    // anything trips it.
    if proj.index == 0 {
        return Err(TCErr::NotImplemented(NOT_A_PROJECTION));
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
        return crate::rules::type_error(tc, TypeError::CannotEliminateWithProjection(d0));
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
    check_parameters(tc, qr, r, vs)?;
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

/// `disambiguateProjection h ambD b` (`Rules/LHS.hs:1770`).
///
/// # Deviation from the Haskell original: one pass, and ambiguity is refused
///
/// Upstream tries the candidates twice — first forbidding new constraints,
/// then allowing them but insisting the solution be unique — and reports
/// `AmbiguousProjection` if two survive.  This port makes one pass and refuses
/// outright if more than one candidate applies.  A second pass can only ever
/// *accept* something the first did not, so running one is the over-rejecting
/// direction; and refusing an ambiguity rather than picking is the same trade
/// [`disambiguate_constructor`] already makes, for the same reason — choosing
/// the wrong projection here means checking the right-hand side against the
/// wrong field's type.
///
/// # Why the ambiguous arm is *not* `AmbiguousProjection`
///
/// It would be the wrong name, and demonstrably so.  Upstream's guard is
///
/// ```haskell
/// (_ , (d, _) : disambs) | constraintsOk <= null disambs -> success
/// ```
///
/// and the first pass runs with `constraintsOk = False`, for which
/// `False <= null disambs` holds **whatever `disambs` is**.  So on two or more
/// surviving candidates upstream's first pass does not report an ambiguity at
/// all — it commits to the head of the list and succeeds.  `AmbiguousProjection`
/// is raised only by the *second* pass, which this port does not run, and only
/// when that pass (with `constraintsOk = True`, i.e. a strictly larger set of
/// survivors) still has two.  Tagging this arm `[AmbiguousProjection]` would
/// therefore print a confident name on a rejection upstream does not make.
/// It stays [`TCErr::NotImplemented`], which is exit 86 and claims nothing.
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
        crate::rules::type_error(tc, TypeError::CannotEliminateWithProjection(d))
    };
    let bb = crate::reduce::whnf(tc, b.term)?;
    // A **blocked** target is not `notRecord`'s verdict, whatever upstream's
    // `blk` argument suggests.  `wrongProj` is a `softTypeError`, and when the
    // target is a meta the surrounding `checkLHS` is itself running under a
    // constraint that upstream re-parks; what the user sees is the enclosing
    // `[UnsolvedConstraints]`, with this error quoted *inside* it.
    // `test/Fail/Issue950b` is exactly that golden (`f : ?`, `x f = ?`), and
    // `test/Succeed/Issue2288b` is a program `agda` **accepts** that reaches
    // here the same way.  This port has no deferral, so the honest answer on a
    // blocked target is that the verdict is not ours to give.
    if let crate::syntax_internal::Blocked::Blocked(..) = bb {
        return Err(TCErr::NotImplemented(
            "a projection whose target type is still blocked (upstream re-parks \
             this as a constraint and reports UnsolvedConstraints)",
        ));
    }
    let head = bb.ignore();
    let Term::Def(r, _) = tc.st.terms.term(head) else {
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
        return match tc.st.terms.term(head) {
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
    let rd = match tc.st.def_id(r).and_then(|i| tc.st.definition(i)) {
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

    let mut hits: Vec<(QNameId, Type, ArgInfo, ArgInfo)> = Vec::new();
    let mut first_err: Option<TCErr> = None;
    // Whether **any** candidate was discarded for a reason this port does not
    // stand behind (a [`TCErr::NotImplemented`] out of [`try_proj`]).  See the
    // `0` arm below for what it is for.
    let mut any_unported: Option<TCErr> = None;
    for q in amb.get_ambiguous().iter() {
        let d0 = tc.st.terms.intern_qname(q.clone());
        match try_soft(tc, |tc| try_proj(tc, &fs, r, &vs, h, d0)) {
            Ok(hit) => {
                if !hits.iter().any(|(x, _, _, _)| *x == hit.0) {
                    hits.push(hit);
                }
            }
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
            let (d0, pty, fi, pi_) = hits.pop().expect("checked length");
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
        _ => Err(TCErr::NotImplemented(
            "ambiguous projection pattern (needs disambiguateProjection's second pass)",
        )),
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
    let Some((orig, amb)) = p.thing.thing.is_proj_p() else {
        // `softTypeError $ CannotEliminateWithPattern block p (unArg target)`
        // (`Rules/LHS.hs:1104`), upstream's sole raise site for the
        // constructor.  The blocker is not computed: upstream's is
        // `isBlocked target`, and this port drops it along with the pattern
        // and the type because nothing renders them.
        //
        // # A path-typed target is no longer a special case here
        //
        // This site used to refuse whenever the target was a path type: this
        // port's `pi_view` stopped at the path where upstream's
        // `updateProblemRest` uses `telViewUpToPathBoundary'`, so an interval
        // pattern was left over exactly where upstream has none.
        // [`update_problem_rest`] now peels paths as upstream does, so a
        // pattern left over at a path target is a real
        // `CannotEliminateWithPattern`, as it is upstream.
        //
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
    let target2 = tc.add_context_tele(&tel, |tc| {
        let es = patterns_to_elims(tc, &ip)?;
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
        psplit: st.psplit.clone(),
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
        psplit: st.psplit.clone(),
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

fn fibrancy(tc: &Tc<'_>, s: crate::syntax_internal::SortId) -> Option<Fibrancy> {
    use crate::syntax_internal::{Sort, Univ};
    let both = |b: bool| {
        Some(Fibrancy {
            fibrant: b,
            cofibrant: b,
        })
    };
    match tc.st.terms.sort(s) {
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
/// # Where it deviates: `Nothing` refuses, and it costs one `Succeed` case
///
/// Upstream's two predicates return a `Bool` for every sort a reduced
/// `Sort` can be, because the four compound rows are `__IMPOSSIBLE__` there.
/// This port has no such guarantee — a sort may still be a `PiSort` or an
/// unsolved `MetaS` after [`crate::conversion::sorts::reduce_sort`] — so
/// [`fibrancy`] answers `None` and the split is refused with
/// `NotImplemented`.
///
/// `isFibrant'`'s `Left b` row is folded into that same `None`, and **this is
/// not the same verdict upstream reaches.**  It was measured, not assumed.
/// `isFibrant'` opens with `ifBlocked (getSort s)`, and the `Left b` it
/// produces for a sort meta goes to `softTypeError`, which the left-hand-side
/// checker turns into a *postponed* constraint rather than a rejection.  Both
/// outcomes were run against `agda` 2.9.0:
///
/// * `~/agda/test/Succeed/Issue4899` — `f : (x : Unit) → _` under `--cubical`,
///   split on `unit` while the codomain is still a meta.  `agda` **accepts**:
///   the check is postponed, the meta is later solved to `x ≡ x`, and the
///   re-run finds a fibrant target.
/// * The same file with the meta left unsolved and the right-hand side in
///   `SSet` — `agda` reports `[UnsolvedConstraints]` whose body is the
///   postponed `[SortOfSplitVarError]`, "blocked on _5".
///
/// So upstream neither accepts nor rejects a blocked target: it waits.  This
/// port has no postponement channel in `rules::lhs`, and of the two verdicts
/// it can give, refusing is the one that cannot be a wrong accept.  The
/// measured price is exactly one case, `Succeed/Issue4899`, which this build
/// used to accept and now exits 86 on; the price of the other choice is
/// accepting an elimination out of a fibrant type into a sort that later
/// turns out to be strict.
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
        tc.st.terms.sort(asort),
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
        return crate::rules::type_error(tc, TypeError::SortOfSplitVarError);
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
    let verdicts: Vec<(Option<Fibrancy>, Vec<Option<Fibrancy>>)> =
        tc.add_context_tele(&tel, |tc| {
            let ts = crate::conversion::sorts::reduce_sort(tc, target.sort)?.ignore();
            let tf = fibrancy(tc, ts);
            let mut ds = Vec::with_capacity(doms.len());
            for d in &doms {
                let dt = crate::rules::term::dom_type(tc, *d);
                let s = crate::conversion::sorts::reduce_sort(tc, dt.sort)?.ignore();
                ds.push(fibrancy(tc, s));
            }
            TCM::Ok(vec![(tf, ds)])
        })?;
    let (tf, ds) = &verdicts[0];

    match tf {
        None => {
            return Err(TCErr::NotImplemented(
                "a two-level fibrancy check on a target whose sort this build \
                 cannot classify (checkSortOfSplitVar's checkIsFibrant on an \
                 unsolved sort meta, where upstream postpones the clause and \
                 this build has no postponement channel in the LHS checker -- \
                 test/Succeed/Issue4899)",
            ));
        }
        Some(f) if !f.fibrant => {
            return crate::rules::type_error(tc, TypeError::SortOfSplitVarError)
        }
        Some(_) => {}
    }
    for d in ds {
        match d {
            None => {
                return Err(TCErr::NotImplemented(
                    "a two-level fibrancy check on a telescope entry whose sort \
                     this build cannot classify (checkSortOfSplitVar's \
                     checkIsCoFibrant)",
                ))
            }
            Some(f) if !f.cofibrant => {
                return crate::rules::type_error(tc, TypeError::SortOfSplitVarError)
            }
            Some(_) => {}
        }
    }
    Ok(())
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

    let (dr, d, pars, ixs) = {
        let r = tc.add_context_tele(&d1, |tc| is_data_or_record_type(tc, a))?;
        match r {
            // `Datatype{} -> do whenM (isInterval a) $ hardTypeError =<<
            // notData`: `I` is bound as a `data` type with `i0`/`i1` as its
            // constructors (`Rules/Builtin.hs` `BuiltinData`), and this is the
            // one line that keeps a clause from splitting on it --
            // `test/Fail/NoSplitInterval`.  A split on the interval would
            // give a function on `I` a non-path-respecting definition.
            Some(x) if is_interval_name(tc, x.1) => {
                return tc.add_context_tele(&d1, |tc| {
                    crate::rules::type_error(
                        tc,
                        TypeError::SplitError(crate::monad::base::SplitError::NotADatatype),
                    )
                })
            }
            Some(x) => x,
            None => {
                if tc.add_context_tele(&d1, |tc| not_data_by_shape(tc, a))? {
                    return tc.add_context_tele(&d1, |tc| {
                        crate::rules::type_error(
                            tc,
                            TypeError::SplitError(crate::monad::base::SplitError::NotADatatype),
                        )
                    });
                }
                return Err(TCErr::NotImplemented(
                    "constructor pattern at a type that is neither a data nor a \
                     record type (an unchecked signature, an abstract type, a \
                     variable, or a Def this build does not reduce)",
                ));
            }
        }
    };

    // `checkMatchingAllowed mf d dr` — "No splitting on e.g. coinductive
    // constructors."  There is nothing to check for a `data` type here
    // (upstream's `IsData` arm is about *let*-patterns, which this port does not
    // reach), and for a record it is the guard that keeps a match on a
    // coinductive constructor out.  That is not a message-quality matter: a
    // clause that matches on a coinductive record's constructor has forced the
    // value, and the guardedness checker's whole argument is that it cannot be.
    if dr == DataOrRecord::IsRecord {
        check_matching_allowed(tc, d)?;
    }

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
    // `Just UType{} -> whenM isTwoLevelEnabled checkFibrantSplit`, the other
    // arm of the same `case sortUniv sa of`.  `st.target` is upstream's
    // `Just target` at `Rules/LHS.hs:1395`; the context it is stated in is
    // `st.tel`, i.e. Δ₁(x:A)Δ₂, which is what [`check_fibrant_split`] adds.
    check_fibrant_split(tc, dr, asort, &st.tel, delta2, Some(st.target))?;

    // "The type of the constructor will end in an application of the datatype."
    //
    // `(TelV gamma (El _ ctarget), boundary) <- telViewPathBoundary b`.  An
    // ordinary constructor's type ends in `D pars ixs`, so the boundary is
    // empty and this is the plain `Pi` view.  A non-empty boundary means a
    // *higher* (path) constructor, whose split needs the boundary threaded
    // into `crho = ConP c cpi (telePatterns gamma boundary)` and the whole
    // higher-inductive-type machinery behind it; that is refused, not
    // approximated.
    let (gamma, ctarget, cboundary) =
        tc.add_context_tele(&d1, |tc| crate::telescope::tel_view_path_boundary(tc, b))?;
    if !cboundary.is_empty() {
        return Err(TCErr::NotImplemented(
            "splitting on a higher (path) constructor (Rules/LHS.hs splitCon's \
             telViewPathBoundary boundary)",
        ));
    }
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
    /// `otherPatterns`: how many equations were none of the above.
    ///
    /// Upstream keeps the patterns; nothing reads them but
    /// `unless (null otherPats) __IMPOSSIBLE__`, so only the count is kept.
    /// It is non-zero exactly while a split is in progress — see
    /// [`get_leftover_patterns`]'s catch-all arm.
    others: usize,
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
        // `unless (null otherPats) __IMPOSSIBLE__` (`Rules/LHS.hs:789`): by
        // the time the problem is solved every pattern has been classified.
        if lo.others != 0 {
            return crate::monad::base::impossible();
        }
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
        psplit: st.psplit,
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

/// `IsOne φ` is empty exactly when `φ` has no consistent face.
///
/// `Coverage.hs` `isDatatype`, the row `splitLast` reaches from
/// `checkEmptyType`:
///
/// ```haskell
/// Def d [Apply phi] | Just d == mIsOne -> do
///   xs <- liftTCM $ decomposeInterval =<< reduce (unArg phi)
///   if null xs
///      then return $ (IsData, d, mkSSet 0, [phi], [], [], NotHIT)
///      else throw NotADatatype
/// ```
///
/// i.e. `IsOne φ` behaves as a data type with **no constructors** when
/// `decomposeInterval` (which discards inconsistent conjuncts such as
/// `i ∧ ~ i`) finds no face, so the split produces no clauses and the type is
/// empty.  `Partial i0 A` is `.(IsOne i0) → A`, and this is what lets
/// `λ { () }` inhabit it (`Cubical.Core.Primitives`'s `sys3`).
///
/// Only `φ` itself is reduced, and only to weak head normal form, as upstream
/// does: `decomposeInterval` views each connective's operands without
/// reducing them, so a `φ` whose emptiness only shows after reducing a
/// subterm is *not* empty here -- in either implementation.
fn is_empty_is_one(tc: &mut Tc<'_>, head: TermId) -> TCM<bool> {
    let Term::Def(d, _) = tc.st.terms.term(head) else {
        return Ok(false);
    };
    if crate::monad::builtin::get_builtin_name(tc.st, agda_syntax::builtin::BuiltinId::BuiltinIsOne)
        != Some(d)
    {
        return Ok(false);
    }
    let es = tc.st.terms.spine(head).to_vec();
    let [crate::syntax_internal::Elim::Apply(_, phi)] = es[..] else {
        return Ok(false);
    };
    let phi = crate::reduce::reduce(tc, phi)?;
    let faces = crate::conversion::cubical::decompose_interval(tc, phi)?;
    // `decomposeInterval`'s `traverse BoolSet.toSingleton`: a conjunct that
    // asks a variable to be both `i0` and `i1` is not a face.
    let consistent = faces
        .iter()
        .any(|(bs, _)| bs.values().all(|b| b.to_singleton().is_some()));
    Ok(!consistent)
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
    if is_empty_is_one(tc, head)? {
        return Ok(());
    }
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
