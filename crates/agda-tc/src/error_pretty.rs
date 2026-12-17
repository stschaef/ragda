//! Rendering the body of a type error, as `prettyError` does
//! (`TypeChecking/Errors.hs`), for the constructors whose printer is ported.
//!
//! # How the material gets here
//!
//! Upstream's `TypeError` is a `Closure`: the error together with the whole
//! environment it was raised in — the context, the scope and `envCall`, the
//! innermost `Call`, which is itself a closure.  This port keeps none of
//! that on the hot path (`Call` carries no payload, a `Closure` is four
//! handles, and the scope is not recorded at all), because a batch run that
//! accepts never prints.
//!
//! So the material is recorded only when an error has been raised.  A
//! declaration that fails is rolled back to its start
//! (`rules::decl::undo_on_error`); if the error is one whose body this module
//! can render, the declaration is then checked again, in place, with
//! [`ErrorRecords`] installed in `PrintSites::errors`, the body is rendered
//! from that check's own error, and the state is rolled back once more
//! ([`render_in_place`]).  The verdict is the first check's, always; the
//! second supplies words.  While the records are installed:
//!
//! * `checkExpr'` pushes [`Call::Recorded`] with the expression, the type and
//!   the [`PrintSite`] (`Tc::trace_call_rec`), and every other upstream
//!   `traceCall` this port has no frame for pushes an [`CallRecord::Opaque`]
//!   marker, so that the innermost *interesting* call (`interestingCall`,
//!   `Monad/Trace.hs:44`) is never silently an outer one;
//! * `fail_conversion` records the [`PrintSite`] of the error;
//! * `addConstraint` records the call and naming site of each constraint, and
//!   waking it reinstalls them (`withConstraint`'s `enterClosure`).
//!
//! The second check must reproduce the first one's tag and range, or nothing
//! is printed; and anything this module is not sure of — a frame it cannot
//! render, a context whose names it cannot line up, a metavariable, a term
//! the reifier refuses — makes it print nothing rather than something wrong.
//! The caller then keeps the tag-only form.

use std::rc::Rc;

use agda_syntax::abstract_syntax::{self as a, name::Name as AName};
use agda_syntax::common::pretty::{empty, fsep, nest, pwords, render, render_noted, sep, text, vcat, Doc, Pretty};
use agda_syntax::common::Hiding;
use agda_syntax::scope::base::ScopeInfo;
use rustc_hash::FxHashMap;

use crate::interaction::abs_to_con::AbsToCon;
use crate::interaction::goals::{a2c_builtins_of, context_names, PrintState};
use crate::interaction::reify::{PrintOptions, Reifier};
use crate::monad::base::{
    Call, CallNode, ColdEnv, Comparison, ConvZip, ModuleId, ScopeId, Tc, TypeError, TypeErrorData,
    TCM,
};
use crate::monad::context::{CheckpointId, Context};
use crate::monad::state::{ConstraintId, TCState};
use crate::syntax_internal::{Persistent, Term, TermId, Type};

/* -------------------------------------------------------------------------- */
/* What a rendering run records                                               */
/* -------------------------------------------------------------------------- */

/// What `buildClosure` would capture, as far as printing reads it: the
/// context with the elaborator's names for it, the scope, and the module.
#[derive(Clone, Debug)]
pub struct PrintSite {
    pub context: Context,
    pub checkpoint: CheckpointId,
    pub vars: Option<Rc<crate::rules::VarStack>>,
    pub scope: ScopeId,
    /// The scope itself, on a run that keeps no
    /// [`DisplaySites`](crate::monad::state::DisplaySites) for
    /// [`PrintSite::scope`] to be a handle into (a batch run): what
    /// [`TCState::saved_scope`] answered here, which
    /// [`TCState::whole_scope_of`] makes whole when something is printed.
    pub installed: Option<crate::monad::state::SavedScope>,
    pub module: Option<ModuleId>,
    pub cold: Rc<ColdEnv>,
    /// [`TCState::rollback_count`] here. Upstream prints an error in the
    /// state it was thrown in (`TypeError _ s _`); this port prints in the
    /// final one, which is that state only if nothing was rolled back since.
    pub rollbacks: u64,
}

/// One entry of [`ErrorRecords::sites`]: where an error was raised, and what
/// it prints, as of then.
#[derive(Clone, Debug)]
pub struct ErrorSite {
    pub site: PrintSite,
    /// The `terms` given to [`record_error_site`], `instantiateFull`ed, with
    /// whether a metavariable is left in each.
    pub inst: Vec<Option<(TermId, bool)>>,
    /// The same for the type of the innermost interesting `CheckExprCall`.
    pub frame_ty: Option<Option<(TermId, bool)>>,
    /// The same for the terms of the innermost interesting call, when it is
    /// a [`CallRecord::MetaSolution`] or a [`CallRecord::TargetType`]: the
    /// call's index, and its terms in the order the record lists them.
    pub frame_terms: Option<(u32, Vec<Option<(TermId, bool)>>)>,
    /// `SplitError.UnificationStuck`'s payload, for an error raised with one
    /// ([`record_unification_stuck`]).
    pub unif: Option<Rc<UnifStuckRecord>>,
}

/// The arguments of `UnificationStuck b c tel cIxs gIxs errs`
/// (`Rules/LHS.hs:1494`) that its message prints: the constructor, the
/// telescope `tel` the indices live in (as a site whose `binders` innermost
/// entries are `tel`), the indices with their `ArgInfo`s, and the failures.
#[derive(Debug)]
pub struct UnifStuckRecord {
    con: crate::syntax_internal::QNameId,
    site: PrintSite,
    binders: u32,
    cixs: Vec<(agda_syntax::common::ArgInfo, Option<(TermId, bool)>)>,
    gixs: Vec<(agda_syntax::common::ArgInfo, Option<(TermId, bool)>)>,
    errs: Vec<Rc<UnifFailure>>,
}

/// A `UnificationFailure` (`Rules/LHS/Unify/Types.hs`) as its message
/// prints it: `addContext tel` (a site whose `binders` innermost entries are
/// `tel`) and the failure's terms, frozen when it was raised.
#[derive(Debug)]
pub struct UnifFailure {
    kind: UnifFailureKind,
    site: PrintSite,
    binders: u32,
    terms: Vec<Option<(TermId, bool)>>,
}

#[derive(Clone, Copy, Debug)]
enum UnifFailureKind {
    /// `UnifyReflexiveEq tel a u`: terms `[a, u]`.
    ReflexiveEq,
    /// `UnifyIndicesNotVars tel a u v ixs`: terms `[a, u, v, ixs..]`.
    IndicesNotVars,
    /// `UnifyRecursiveEq tel a i u`: terms `[a, var i, u]`.
    RecursiveEq,
}

/// `UnifyRecursiveEq (varTel s) a i u` (`Unify.hs:912`), while recording;
/// `x` is `var i`.
pub fn unif_failure_recursive(
    tc: &mut Tc<'_>,
    var_tel: &crate::syntax_internal::Telescope,
    a: TermId,
    x: TermId,
    u: TermId,
) -> Option<Rc<UnifFailure>> {
    if !recording(tc) {
        return None;
    }
    Some(Rc::new(unif_failure(tc, UnifFailureKind::RecursiveEq, var_tel, &[a, x, u])))
}

/// `UnifyReflexiveEq (varTel s) a u` (`Unify.hs:542`), while recording.
pub fn unif_failure_reflexive(
    tc: &mut Tc<'_>,
    var_tel: &crate::syntax_internal::Telescope,
    a: TermId,
    u: TermId,
) -> Option<Rc<UnifFailure>> {
    if !recording(tc) {
        return None;
    }
    Some(Rc::new(unif_failure(tc, UnifFailureKind::ReflexiveEq, var_tel, &[a, u])))
}

/// `UnifyIndicesNotVars (varTel s `abstract` eqTel s) a (raise n u) (raise n
/// v) (raise (n-k) ixs)` (`Unify.hs:634-638`), while recording; `tel` and
/// the terms are given already abstracted and raised.
pub fn unif_failure_indices_not_vars(
    tc: &mut Tc<'_>,
    tel: &crate::syntax_internal::Telescope,
    a: TermId,
    u: TermId,
    v: TermId,
    ixs: &[TermId],
) -> Option<Rc<UnifFailure>> {
    if !recording(tc) {
        return None;
    }
    let mut ts = vec![a, u, v];
    ts.extend(ixs.iter().copied());
    Some(Rc::new(unif_failure(tc, UnifFailureKind::IndicesNotVars, tel, &ts)))
}

/// The current site with `tel` added to its context (`addContext tel`, for
/// printing), but not to its checkpoint: the checkpoint `add_context_tele`
/// makes is gone once the soft error that carries the site is caught (a
/// rollback truncates the checkpoints).  [`tel_env`] says how many entries
/// the checkpoint does not cover.
fn tel_site(tc: &mut Tc<'_>, tel: &crate::syntax_internal::Telescope) -> PrintSite {
    let mut site = current_site(tc);
    site.context = tc.add_context_tele(tel, |tc| tc.env.context.clone());
    site
}

fn unif_failure(
    tc: &mut Tc<'_>,
    kind: UnifFailureKind,
    tel: &crate::syntax_internal::Telescope,
    terms: &[TermId],
) -> UnifFailure {
    let site = tel_site(tc, tel);
    let terms = terms.iter().map(|t| freeze(tc, *t)).collect();
    UnifFailure { kind, site, binders: tel.len() as u32, terms }
}

/// Record the error site of a `SplitError.UnificationStuck` with its
/// payload (`stuck b errs`, `Rules/LHS.hs:1494`); `0` when not recording, or
/// when `cIxs` and `gIxs` differ in length (upstream's `__IMPOSSIBLE__`
/// guard of the printer, and here the sign of an `ArgInfo` not read).
pub fn record_unification_stuck(
    tc: &mut Tc<'_>,
    con: crate::syntax_internal::QNameId,
    tel: &crate::syntax_internal::Telescope,
    cixs: &[(agda_syntax::common::ArgInfo, TermId)],
    gixs: &[(agda_syntax::common::ArgInfo, TermId)],
    errs: Vec<Rc<UnifFailure>>,
) -> u32 {
    if !recording(tc) || cixs.len() != gixs.len() {
        return 0;
    }
    let rec = unif_stuck_record(tc, con, tel, cixs, gixs, errs);
    attach_unification_stuck(tc, rec)
}

fn unif_stuck_record(
    tc: &mut Tc<'_>,
    con: crate::syntax_internal::QNameId,
    tel: &crate::syntax_internal::Telescope,
    cixs: &[(agda_syntax::common::ArgInfo, TermId)],
    gixs: &[(agda_syntax::common::ArgInfo, TermId)],
    errs: Vec<Rc<UnifFailure>>,
) -> Rc<UnifStuckRecord> {
    let site = tel_site(tc, tel);
    let mut fr = |xs: &[(agda_syntax::common::ArgInfo, TermId)]| {
        xs.iter().map(|(i, t)| (i.clone(), freeze(tc, *t))).collect::<Vec<_>>()
    };
    let cixs = fr(cixs);
    let gixs = fr(gixs);
    Rc::new(UnifStuckRecord { con, site, binders: tel.len() as u32, cixs, gixs, errs })
}

/// The coverage checker's `stuck Nothing errs` (`Coverage.hs:1053`), while
/// recording: its `UnificationStuck` payload, kept in
/// [`ErrorRecords::coverage_unif`] until `cover`'s `splitError` raises the
/// error ([`take_unification_stuck`]).  This port carries the stuck split
/// out of `split` as a `NotImplemented` marker
/// ([`crate::coverage::split::CERTIFIED_UNIFICATION_STUCK`]), which has no
/// room for it.
pub fn stash_unification_stuck(
    tc: &mut Tc<'_>,
    con: crate::syntax_internal::QNameId,
    tel: &crate::syntax_internal::Telescope,
    cixs: &[(agda_syntax::common::ArgInfo, TermId)],
    gixs: &[(agda_syntax::common::ArgInfo, TermId)],
    errs: Vec<Rc<UnifFailure>>,
) {
    if !recording(tc) {
        return;
    }
    let rec = (cixs.len() == gixs.len()).then(|| unif_stuck_record(tc, con, tel, cixs, gixs, errs));
    if let Some(e) = records(tc) {
        e.coverage_unif = rec;
    }
}

/// A stuck coverage split whose payload is not known: a later
/// [`take_unification_stuck`] finds nothing.
pub fn stash_unification_stuck_none(tc: &mut Tc<'_>) {
    if let Some(e) = records(tc) {
        e.coverage_unif = None;
    }
}

/// Forget the payload [`stash_unification_stuck`] kept, before one more
/// split is tried.
pub fn clear_unification_stuck(tc: &mut Tc<'_>) -> Option<Rc<UnifStuckRecord>> {
    records(tc).and_then(|e| e.coverage_unif.take())
}

/// Record the error site of the coverage checker's `UnificationStuck`, as
/// raised by `splitError`, with the payload `rec` its split kept; `0` with
/// none.
pub fn take_unification_stuck(tc: &mut Tc<'_>, rec: Option<Rc<UnifStuckRecord>>) -> u32 {
    match rec {
        Some(rec) if recording(tc) => attach_unification_stuck(tc, rec),
        _ => 0,
    }
}

fn attach_unification_stuck(tc: &mut Tc<'_>, rec: Rc<UnifStuckRecord>) -> u32 {
    let i = record_error_site(tc, &[]);
    if let Some(e) = records(tc) {
        if let Some(es) = i.checked_sub(1).and_then(|i| e.sites.get_mut(i as usize)) {
            es.unif = Some(rec);
        }
    }
    i
}

/// One entry of [`ErrorRecords::calls`].
#[derive(Clone, Debug)]
pub enum CallRecord {
    /// `CheckExprCall cmp e t`.
    ///
    /// `expr` is filled in only for a frame an error or a constraint may print
    /// ([`ErrorRecords::wanted`], [`trace_check_expr`]); `range` is the
    /// expression's, which the frame walk needs either way.
    CheckExpr {
        expr: Option<Box<a::Expr>>,
        range: agda_syntax::position::Range,
        ty: Persistent<Type>,
        site: PrintSite,
    },
    /// An interesting upstream call this port does not render.  Being the
    /// innermost interesting call makes the error print nothing.
    Opaque(&'static str),
    /// `CheckFunDefCall _ f _ _`, as `checkIApplyConfluence_` traces it
    /// (`IApplyConfluence.hs:64`): `fsep $ pwords "when checking the
    /// definition of" ++ [prettyTCM f]` (`Pretty/Call.hs`).
    ///
    /// Also `checkFunDefS`' `traceCall (CheckFunDefCall (getRange i) name
    /// True)` (`Rules/Def.hs:256`), whose range `range` is.
    FunDef { f: crate::syntax_internal::QNameId, range: Option<agda_syntax::position::Range>, site: PrintSite },
    /// `CheckIApplyConfluence _ f lhs u_e v_e ty`, traced around one face's
    /// comparison in `checkIApplyConfluence` (`IApplyConfluence.hs:128`).
    /// The terms are frozen as [`ErrorSite::inst`] is.  `err` is the
    /// simplified left- and right-hand side of a conversion error raised
    /// under it in this same context, for `maybeDropCall`.
    IApplyConfluence {
        f: crate::syntax_internal::QNameId,
        fn_: Option<(TermId, bool)>,
        l: Option<(TermId, bool)>,
        /// `v` as compared: the call keeps it unsimplified.
        r: Option<(TermId, bool)>,
        /// `simplify v`, which `maybeDropCall` compares (`v_p`).
        r_simp: Option<(TermId, bool)>,
        site: PrintSite,
        err: Option<(Option<(TermId, bool)>, Option<(TermId, bool)>)>,
    },
    /// An upstream call that `interestingCall` says is not one (it does not
    /// become `envCall`) and that has no range.
    Uninteresting,
    /// An upstream call that is not interesting but has a range, which
    /// becomes `envRange` (`traceClosureCall`), e.g. `CheckArguments` with no
    /// arguments; or a `setCurrentRange` (which is `traceCall (SetRange r)`).
    /// Skipped for the frame, but the error's range is then not known.
    RangeOnly(&'static str),
    /// `setCurrentRange r` (`traceCall (SetRange r)`) whose range is known: the
    /// error's range, if no inner call has one.  Skipped for the frame.
    SetRange(agda_syntax::position::Range),
    /// `CheckMetaSolution r m a v` (`MetaVars.hs:906`, `:1461`, `:1467`):
    /// the solution `v` of `m` checked against `a`, in the closure the call
    /// was traced in (`site`).  `range` is `getRange m`, when known.  The
    /// terms are promoted; they are frozen as the error's are when an error
    /// is raised under the call ([`ErrorSite::frame_terms`]).
    MetaSolution {
        m: agda_syntax::common::MetaId,
        a: TermId,
        v: TermId,
        range: Option<agda_syntax::position::Range>,
        site: PrintSite,
    },
    /// `CheckTargetType r infTy expTy` (`Rules/Application.hs:793`), as
    /// [`CallRecord::MetaSolution`].
    TargetType {
        inf: TermId,
        exp: TermId,
        range: Option<agda_syntax::position::Range>,
        site: PrintSite,
    },
    /// `CheckWithFunctionType a` (`Rules/Def.hs:1219`), as
    /// [`CallRecord::MetaSolution`].  The call has no range; `range` is the
    /// `setCurrentRange cs` right around it.
    WithFunctionType {
        a: TermId,
        range: Option<agda_syntax::position::Range>,
        site: PrintSite,
    },
    /// `CheckDotPattern e v` (`Rules/LHS.hs:397`): the dot pattern's
    /// expression, and the value inferred for it (frozen at the error, as
    /// [`CallRecord::MetaSolution`]'s terms).
    DotPattern {
        expr: Box<a::Expr>,
        v: TermId,
        range: Option<agda_syntax::position::Range>,
        site: PrintSite,
    },
    /// `CheckPattern p tel a` (`Rules/LHS.hs:1048`): the pattern, and the
    /// site with `tel`, the problem's telescope, as its `binders` innermost
    /// entries; `ty` is `a`, in that context (frozen at the error, as
    /// [`CallRecord::MetaSolution`]'s terms).
    CheckPattern {
        pat: Box<a::Pattern>,
        ty: TermId,
        binders: u32,
        range: Option<agda_syntax::position::Range>,
        site: PrintSite,
    },
    /// `CheckPatternLinearityType x` / `CheckPatternLinearityValue x`
    /// (`Rules/LHS.hs:543-546`): `value` says which; `name` is `pretty x`
    /// of the concrete name.
    PatternLinearity {
        value: bool,
        name: String,
        range: Option<agda_syntax::position::Range>,
    },
    /// `CheckLHS lhs` (`Rules/LHS.hs:725`) of a clause: the clause's
    /// left-hand side and the site of its `CheckClause` call, which is this
    /// call's too (`checkClause` enters no context between the two).
    Lhs {
        call: Rc<crate::warning_pretty::ClauseCall>,
        range: Option<agda_syntax::position::Range>,
    },
    /// `CheckArguments sFun es t0 t1` (`Rules/Application.hs:629`): one step
    /// of `checkArgumentsE'`, `fun` the function applied to the arguments
    /// checked so far (`sFun`), `args` the arguments left (`map fst sArgs`)
    /// and `t0` the function's type at the step (`sFunType`), frozen as
    /// [`CallRecord::MetaSolution`]'s terms are.  `range` is `getRange
    /// sFun`.
    CheckArgs {
        fun: Box<a::Expr>,
        args: Vec<agda_syntax::common::NamedArg<a::Expr>>,
        t0: TermId,
        range: agda_syntax::position::Range,
        site: PrintSite,
    },
    /// `InferExpr e` (`Rules/Term.hs`, `inferExpr'`).  `expr` is kept as
    /// [`CallRecord::CheckExpr`]'s is ([`trace_infer_expr`]).
    InferExpr {
        expr: Option<Box<a::Expr>>,
        range: agda_syntax::position::Range,
        site: PrintSite,
    },
}

/// A constraint's `clEnv`, as far as rendering reads it.
#[derive(Clone, Debug)]
pub struct ConstraintRecord {
    pub call: Option<Rc<CallNode>>,
    pub vars: Option<Rc<crate::rules::VarStack>>,
    pub scope: ScopeId,
    /// [`PrintSite::installed`].
    pub installed: Option<crate::monad::state::SavedScope>,
}

/// `PrintSites::errors`: see the module documentation.
#[derive(Debug, Default)]
pub struct ErrorRecords {
    pub calls: Vec<CallRecord>,
    pub sites: Vec<ErrorSite>,
    pub constraints: FxHashMap<ConstraintId, ConstraintRecord>,
    /// Inside a woken constraint: the names and scope of the constraint's own
    /// closure, which the elaborator's environment does not carry.
    pub naming: Option<(Option<Rc<crate::rules::VarStack>>, ScopeId, Option<crate::monad::state::SavedScope>)>,
    /// The scope a site records on a run with no
    /// [`DisplaySites`](crate::monad::state::DisplaySites) table to number
    /// scopes in (a batch run): what `setScope` installed last, under
    /// upstream's `localScope` discipline ([`local_display_scope`]).  The
    /// installed scope the checker reads is not under it, and is left as it
    /// is so that the second check goes as the first did.
    pub scope: crate::monad::state::SavedScope,
    /// `envCurrentModule` when rendering began: the file's top-level module.
    pub top_module: Option<ModuleId>,
    /// The [`CallRecord::CheckExpr`] frames an error site or a constraint has
    /// named as its innermost interesting call: the ones whose expression
    /// must be kept.  See [`trace_check_expr`].
    pub wanted: rustc_hash::FxHashSet<u32>,
    /// A constraint made before these records began was woken
    /// ([`in_constraint`]): an error from it has no frame here, and a check
    /// that starts earlier may have one.
    pub unrecorded_constraint: bool,
    /// The `UnificationStuck` payload of the coverage checker's last stuck
    /// split ([`stash_unification_stuck`]).
    pub coverage_unif: Option<Rc<UnifStuckRecord>>,
}

/// Is error rendering recording?  One load and a branch.
#[inline]
pub fn recording(tc: &Tc<'_>) -> bool {
    tc.st.printing.errors.is_some()
}

fn records<'a>(tc: &'a mut Tc<'_>) -> Option<&'a mut ErrorRecords> {
    tc.st.printing.errors.as_deref_mut()
}

/// The current [`PrintSite`].
pub fn current_site(tc: &Tc<'_>) -> PrintSite {
    let d = tc.st.display.as_deref().filter(|d| !d.batch);
    let naming = tc.st.printing.errors.as_deref().and_then(|e| e.naming.clone());
    let (vars, scope, installed) = match naming {
        Some(n) => n,
        None => (
            tc.env.vars.clone(),
            d.map_or(ScopeId(0), |d| d.current),
            Some(match tc.st.printing.errors.as_deref() {
                Some(e) => e.scope.clone(),
                None => tc.st.saved_scope(),
            }),
        ),
    };
    PrintSite {
        context: tc.env.context.clone(),
        checkpoint: tc.env.current_checkpoint,
        vars,
        scope,
        installed: if scope == ScopeId(0) { installed } else { None },
        module: tc.env.cold.current_module,
        cold: tc.env.cold.clone(),
        rollbacks: tc.st.rollback_count(),
    }
}

/// Record `r` and return the call frame that names it.
pub fn push_call(tc: &mut Tc<'_>, r: CallRecord) -> Call {
    match records(tc) {
        Some(e) => {
            e.calls.push(r);
            Call::Recorded((e.calls.len() - 1) as u32)
        }
        None => Call::SetRange,
    }
}

/// The index of the innermost interesting call on `call`'s chain if it is a
/// recorded call whose expression is kept only when named
/// ([`CallRecord::CheckExpr`], [`CallRecord::InferExpr`]): the frame an error
/// raised there prints (`call_frame` walks the same way).
fn innermost_expr_call(e: &ErrorRecords, call: Option<&Rc<CallNode>>) -> Option<u32> {
    innermost_recorded(e, call).filter(|&i| {
        matches!(e.calls.get(i as usize), Some(CallRecord::CheckExpr { .. } | CallRecord::InferExpr { .. }))
    })
}

/// The index of the innermost interesting call on `call`'s chain, if it is
/// a recorded one (an opaque one included).
fn innermost_recorded(e: &ErrorRecords, call: Option<&Rc<CallNode>>) -> Option<u32> {
    let mut cur = call;
    while let Some(n) = cur {
        match n.call {
            Call::InferVar | Call::InferDef(_) | Call::SetRange | Call::Range => {}
            Call::Recorded(i) => match e.calls.get(i as usize) {
                None
                | Some(CallRecord::Uninteresting | CallRecord::RangeOnly(_) | CallRecord::SetRange(_)) => {}
                Some(
                    CallRecord::CheckExpr { .. }
                    | CallRecord::Opaque(_)
                    | CallRecord::FunDef { .. }
                    | CallRecord::IApplyConfluence { .. }
                    | CallRecord::MetaSolution { .. }
                    | CallRecord::TargetType { .. }
                    | CallRecord::WithFunctionType { .. }
                    | CallRecord::DotPattern { .. }
                    | CallRecord::CheckPattern { .. }
                    | CallRecord::PatternLinearity { .. }
                    | CallRecord::Lhs { .. }
                    | CallRecord::CheckArgs { .. }
                    | CallRecord::InferExpr { .. },
                ) => return Some(i),
            },
            _ => return None,
        }
        cur = n.parent.as_ref();
    }
    None
}

/// `traceCall (CheckExprCall cmp e t)` while rendering records.
///
/// Every frame used to copy its expression on entry, and a frame's
/// expression contains every inner frame's: 10,000 nested applications
/// copied ~50 million nodes (an error anywhere in such a file ran out of
/// 4 GB, where upstream shares one tree).  Only a frame that some error or
/// constraint names as its innermost interesting call is ever printed, and
/// both name it while the frame is still running (`record_error_site`,
/// `record_constraint`, or the error `k` returns), so the expression is
/// copied on the way out, and only then.
pub fn trace_check_expr<R>(
    tc: &mut Tc<'_>,
    e0: &a::Expr,
    t: Type,
    // `getRange (CheckExprCall _ e _)`, for `envRange`.
    range: crate::monad::base::CallRange,
    k: impl FnOnce(&mut Tc<'_>) -> TCM<R>,
) -> TCM<R> {
    crate::rules::term::hl_call(tc, e0, |tc| trace_check_expr_(tc, e0, t, range, k))
}

fn trace_check_expr_<R>(
    tc: &mut Tc<'_>,
    e0: &a::Expr,
    t: Type,
    range: crate::monad::base::CallRange,
    k: impl FnOnce(&mut Tc<'_>) -> TCM<R>,
) -> TCM<R> {
    if !recording(tc) {
        return tc.trace_call_ranged(Call::CheckExpr, range, k);
    }
    let ty = tc.st.terms.promote_ty(t);
    let rec = CallRecord::CheckExpr {
        expr: None,
        range: agda_syntax::position::HasRange::range(e0),
        ty,
        site: current_site(tc),
    };
    let call = push_call(tc, rec);
    let Call::Recorded(i) = call else {
        return tc.trace_call_ranged(call, range, k);
    };
    let r = tc.trace_call_ranged(call, range, k);
    if let Some(e) = records(tc) {
        let named = e.wanted.contains(&i)
            || matches!(&r, Err(crate::monad::base::TCErr::TypeError(d)) if innermost_expr_call(e, d.call.as_ref()) == Some(i));
        if named {
            if let Some(CallRecord::CheckExpr { expr, .. }) = e.calls.get_mut(i as usize) {
                if expr.is_none() {
                    *expr = Some(Box::new(e0.clone()));
                }
            }
        }
    }
    r
}

/// The [`CallRecord::Opaque`] of `CheckPragma`.  A `CheckExprCall` inside one
/// checks an expression the pragma names, whose range here is the name's
/// definition rather than the pragma's (`BUILTIN NATURAL`), so no range is
/// taken from it.
pub const CHECK_PRAGMA: &str = "CheckPragma";

/// `traceCall c` for an upstream call this port has no frame of its own for:
/// a marker while recording, nothing otherwise.
#[inline]
pub fn opaque_call<R>(
    tc: &mut Tc<'_>,
    what: &'static str,
    k: impl FnOnce(&mut Tc<'_>) -> TCM<R>,
) -> TCM<R> {
    if recording(tc) {
        let c = push_call(tc, CallRecord::Opaque(what));
        tc.trace_call(c, k)
    } else {
        k(tc)
    }
}

/// [`opaque_call`] for a call whose `getRange` is `range`: the marker while
/// recording, and the range for `envRange` ([`Tc::trace_range`]) on a run
/// that does not `record_sites`.
#[inline]
pub fn opaque_call_ranged<R>(
    tc: &mut Tc<'_>,
    what: &'static str,
    range: crate::monad::base::CallRange,
    k: impl FnOnce(&mut Tc<'_>) -> TCM<R>,
) -> TCM<R> {
    // `highlightCall` (`Monad/Trace.hs:188`) of the calls that reach here
    // with no `highlightAsTypeChecked` of their own elsewhere: at the
    // `Interactive` level they print around `k`.
    if matches!(what, CHECK_PRAGMA | "CheckPrimitive" | "CheckSectionApplication")
        && crate::interaction::highlighting::interactive(tc)
    {
        let r = match &range {
            crate::monad::base::CallRange::Set(r) => r.clone(),
            crate::monad::base::CallRange::Inherit => agda_syntax::position::Range::None,
            _ => {
                crate::interaction::highlighting::refuse_interactive(tc, "a highlighted call whose range is not known");
                agda_syntax::position::Range::None
            }
        };
        return crate::rules::term::hl_call_at(tc, || r, |tc| opaque_call(tc, what, |tc| tc.trace_range(range, k)));
    }
    opaque_call(tc, what, |tc| tc.trace_range(range, k))
}

/// `traceCall (CheckMetaSolution (getRange m) m a v)` (`MetaVars.hs:906`,
/// `:1461`, `:1467`): a [`CallRecord::MetaSolution`] while recording, the
/// range for `envRange` otherwise (as [`opaque_call_ranged`]).
pub fn meta_solution_call<R>(
    tc: &mut Tc<'_>,
    m: agda_syntax::common::MetaId,
    a: TermId,
    v: TermId,
    range: crate::monad::base::CallRange,
    k: impl FnOnce(&mut Tc<'_>) -> TCM<R>,
) -> TCM<R> {
    if !recording(tc) {
        return tc.trace_range(range, k);
    }
    let site = current_site(tc);
    let a = tc.st.terms.promote(a).get();
    let v = tc.st.terms.promote(v).get();
    let r = known_range(&range);
    let c = push_call(tc, CallRecord::MetaSolution { m, a, v, range: r, site });
    tc.trace_call(c, |tc| tc.trace_range(range, k))
}

/// `traceCall (CheckTargetType r infTy expTy)` (`Rules/Application.hs:793`),
/// as [`meta_solution_call`].
pub fn target_type_call<R>(
    tc: &mut Tc<'_>,
    inf: TermId,
    exp: TermId,
    range: crate::monad::base::CallRange,
    k: impl FnOnce(&mut Tc<'_>) -> TCM<R>,
) -> TCM<R> {
    if !recording(tc) {
        return tc.trace_range(range, k);
    }
    let site = current_site(tc);
    let inf = tc.st.terms.promote(inf).get();
    let exp = tc.st.terms.promote(exp).get();
    let r = known_range(&range);
    let c = push_call(tc, CallRecord::TargetType { inf, exp, range: r, site });
    tc.trace_call(c, |tc| tc.trace_range(range, k))
}

/// `traceCallE (CheckArguments sFun es t0 t1)` of one step of
/// `checkArgumentsE'` (`Rules/Application.hs:629`), while recording: a
/// [`CallRecord::CheckArgs`] frame pushed on the current call, with no range
/// of its own (the step's range frame, under it, has `getRange sFun`).
///
/// `hd` and `done` make `sFun`: `sFun = A.App (defaultAppInfo $ getRange
/// (sFun, arg)) sFun arg` for each argument checked (`:704`).
pub fn push_check_args(
    tc: &mut Tc<'_>,
    hd: &a::Expr,
    done: &[&agda_syntax::common::NamedArg<a::Expr>],
    left: &[&agda_syntax::common::NamedArg<a::Expr>],
    t0: TermId,
    range: &agda_syntax::position::Range,
) {
    if !recording(tc) {
        return;
    }
    use agda_syntax::position::HasRange;
    let mut fun = hd.clone();
    for arg in done {
        let r = fun.range().fuse(&arg.range());
        fun = a::Expr::App(Box::new(a::expr::App {
            info: agda_syntax::info::default_app_info(r),
            fun,
            arg: (*arg).clone(),
        }));
    }
    let site = current_site(tc);
    let t0 = tc.st.terms.promote(t0).get();
    let c = push_call(
        tc,
        CallRecord::CheckArgs {
            fun: Box::new(fun),
            args: left.iter().map(|a| (*a).clone()).collect(),
            t0,
            range: range.clone(),
            site,
        },
    );
    let parent = tc.env.call.take();
    tc.env.call = Some(Rc::new(CallNode::new(c, crate::monad::base::CallRange::Inherit, parent)));
}

/// `setCurrentRange cs $ traceCall NoHighlighting $ traceCall
/// (CheckWithFunctionType a)` (`Rules/Def.hs:1217-1219`): a
/// [`CallRecord::WithFunctionType`] while recording; the range alone
/// otherwise.
pub fn with_function_type_call<R>(
    tc: &mut Tc<'_>,
    a: TermId,
    range: crate::monad::base::CallRange,
    k: impl FnOnce(&mut Tc<'_>) -> TCM<R>,
) -> TCM<R> {
    if !recording(tc) {
        return tc.trace_range(range, k);
    }
    let site = current_site(tc);
    let a = tc.st.terms.promote(a).get();
    let r = known_range(&range);
    let c = push_call(tc, CallRecord::WithFunctionType { a, range: r, site });
    tc.trace_call(c, |tc| tc.trace_range(range, k))
}

/// `traceCall (CheckDotPattern e v)` (`Rules/LHS.hs:397`), as
/// [`meta_solution_call`].
/// A type error `r` with its [`TypeErrorData::site`] set to `site` (from
/// [`record_error_site`]), when `site` is not `0`.
pub fn with_site<T>(r: TCM<T>, site: u32) -> TCM<T> {
    match r {
        Err(crate::monad::base::TCErr::TypeError(mut d)) if site != 0 => {
            d.site = site;
            Err(crate::monad::base::TCErr::TypeError(d))
        }
        r => r,
    }
}

/// `traceCall (CheckPattern p tel a)` (`Rules/LHS.hs:1048`): a
/// [`CallRecord::CheckPattern`] while recording, the range otherwise.
pub fn check_pattern_call<R>(
    tc: &mut Tc<'_>,
    p: &a::Pattern,
    tel: &crate::syntax_internal::Telescope,
    ty: TermId,
    range: crate::monad::base::CallRange,
    k: impl FnOnce(&mut Tc<'_>) -> TCM<R>,
) -> TCM<R> {
    if !recording(tc) {
        return tc.trace_range(range, k);
    }
    let site = tel_site(tc, tel);
    let ty = tc.st.terms.promote(ty).get();
    let r = known_range(&range);
    let c = push_call(
        tc,
        CallRecord::CheckPattern { pat: Box::new(p.clone()), ty, binders: tel.len() as u32, range: r, site },
    );
    tc.trace_call(c, |tc| tc.trace_range(range, k))
}

pub fn dot_pattern_call<R>(
    tc: &mut Tc<'_>,
    e: &a::Expr,
    v: TermId,
    range: crate::monad::base::CallRange,
    k: impl FnOnce(&mut Tc<'_>) -> TCM<R>,
) -> TCM<R> {
    if !recording(tc) {
        return tc.trace_range(range, k);
    }
    let site = current_site(tc);
    let v = tc.st.terms.promote(v).get();
    let r = known_range(&range);
    let c = push_call(tc, CallRecord::DotPattern { expr: Box::new(e.clone()), v, range: r, site });
    tc.trace_call(c, |tc| tc.trace_range(range, k))
}

/// `traceCall (CheckPatternLinearityType x)` (`value` false) or
/// `traceCall (CheckPatternLinearityValue x)` (`Rules/LHS.hs:543-546`), as
/// [`meta_solution_call`].
pub fn pattern_linearity_call<R>(
    tc: &mut Tc<'_>,
    value: bool,
    x: &agda_syntax::concrete::name::Name,
    range: crate::monad::base::CallRange,
    k: impl FnOnce(&mut Tc<'_>) -> TCM<R>,
) -> TCM<R> {
    if !recording(tc) {
        return tc.trace_range(range, k);
    }
    let name = render(&x.pretty());
    let r = known_range(&range);
    let c = push_call(tc, CallRecord::PatternLinearity { value, name, range: r });
    tc.trace_call(c, |tc| tc.trace_range(range, k))
}

/// `traceCall (CheckLHS lhs)` for a clause's left-hand side
/// (`Rules/LHS.hs:725`): a [`CallRecord::Lhs`] while recording, if the
/// clause being checked is known ([`crate::warning_pretty::ClauseCall`]),
/// an opaque marker if not; the range alone otherwise (as
/// [`opaque_call_ranged`]).
pub fn lhs_call<R>(
    tc: &mut Tc<'_>,
    range: crate::monad::base::CallRange,
    k: impl FnOnce(&mut Tc<'_>) -> TCM<R>,
) -> TCM<R> {
    if !recording(tc) {
        return tc.trace_range(range, k);
    }
    let rec = match tc.st.printing.clause_call.clone() {
        Some(call) => CallRecord::Lhs { call, range: known_range(&range) },
        None => CallRecord::Opaque("CheckLHS"),
    };
    let c = push_call(tc, rec);
    tc.trace_call(c, |tc| tc.trace_range(range, k))
}

/// `traceCall (InferExpr e)` while recording: as [`trace_check_expr`], the
/// expression is copied on the way out, and only for a frame an error or a
/// constraint names.  `k` alone otherwise.
pub fn trace_infer_expr<R>(
    tc: &mut Tc<'_>,
    e0: &a::Expr,
    k: impl FnOnce(&mut Tc<'_>) -> TCM<R>,
) -> TCM<R> {
    if !recording(tc) {
        return k(tc);
    }
    let rec = CallRecord::InferExpr {
        expr: None,
        range: agda_syntax::position::HasRange::range(e0),
        site: current_site(tc),
    };
    let call = push_call(tc, rec);
    let Call::Recorded(i) = call else {
        return tc.trace_call(call, k);
    };
    let r = tc.trace_call(call, k);
    if let Some(e) = records(tc) {
        let named = e.wanted.contains(&i)
            || matches!(&r, Err(crate::monad::base::TCErr::TypeError(d)) if innermost_expr_call(e, d.call.as_ref()) == Some(i));
        if named {
            if let Some(CallRecord::InferExpr { expr, .. }) = e.calls.get_mut(i as usize) {
                if expr.is_none() {
                    *expr = Some(Box::new(e0.clone()));
                }
            }
        }
    }
    r
}

/// A call's `getRange`, for `envRange`, when this port knows it (`None`
/// for a call with no range, which the frame walk does not look past).
fn known_range(r: &crate::monad::base::CallRange) -> Option<agda_syntax::position::Range> {
    match r {
        crate::monad::base::CallRange::Set(r) => Some(r.clone()),
        _ => None,
    }
}

/// `traceCall (CheckFunDefCall (getRange f) f False)` around
/// `checkIApplyConfluence_`'s clauses (`IApplyConfluence.hs:64`): a
/// [`CallRecord::FunDef`] while recording, nothing otherwise (the clauses
/// set their own ranges).
pub fn fun_def_call<R>(
    tc: &mut Tc<'_>,
    f: crate::syntax_internal::QNameId,
    k: impl FnOnce(&mut Tc<'_>) -> TCM<R>,
) -> TCM<R> {
    if recording(tc) {
        let site = current_site(tc);
        let c = push_call(tc, CallRecord::FunDef { f, range: None, site });
        tc.trace_call(c, k)
    } else {
        k(tc)
    }
}

/// `traceCall (CheckFunDefCall (getRange i) name True)` of `checkFunDefS`
/// (`Rules/Def.hs:256`): a [`CallRecord::FunDef`] while recording, the
/// range for `envRange` otherwise (as [`opaque_call_ranged`]).
pub fn fun_def_call_ranged<R>(
    tc: &mut Tc<'_>,
    f: crate::syntax_internal::QNameId,
    range: crate::monad::base::CallRange,
    k: impl FnOnce(&mut Tc<'_>) -> TCM<R>,
) -> TCM<R> {
    if !recording(tc) {
        return tc.trace_range(range, k);
    }
    let site = current_site(tc);
    let r = known_range(&range);
    let c = push_call(tc, CallRecord::FunDef { f, range: r, site });
    tc.trace_call(c, |tc| tc.trace_range(range, k))
}

/// `traceCall (CheckIApplyConfluence (getRange cl) f (applySubst phi lhs)
/// u_e v_e ty) (compareTerm cmp ty u v `catchError` maybeDropCall)`
/// (`IApplyConfluence.hs:118-147`), while recording; `k` alone otherwise.
///
/// `u_e`/`v_e` are `simplify u`/`simplify v`, which upstream prints right
/// away (`u_p`, `v_p`).  `maybeDropCall` compares them with the printed,
/// simplified sides of a conversion error raised under the call; that
/// comparison is made when the error is rendered ([`call_frame`]), from the
/// sides simplified here, in the error's context.  They are kept only when
/// the error was raised in this very context (same checkpoint and length:
/// upstream's `cutConversionErrors` has re-closed it there) with nothing
/// `seek` moves into it.
pub fn iapply_confluence_call(
    tc: &mut Tc<'_>,
    f: crate::syntax_internal::QNameId,
    fn_: TermId,
    u: TermId,
    v: TermId,
    k: impl FnOnce(&mut Tc<'_>) -> TCM<()>,
) -> TCM<()> {
    if !recording(tc) {
        return k(tc);
    }
    let simp = |tc: &mut Tc<'_>, t: TermId| -> Option<(TermId, bool)> {
        let t = crate::reduce::simplify(tc, t).ok()?;
        freeze(tc, t)
    };
    let site = current_site(tc);
    let fn_ = freeze(tc, fn_);
    let l = simp(tc, u);
    // `why = CheckIApplyConfluence (getRange cl) f (applySubst phi lhs) u_e
    // v ty`: the call has `v` itself; only `v_p` is of `simplify v`.
    let r = freeze(tc, v);
    let r_simp = simp(tc, v);
    let c = push_call(tc, CallRecord::IApplyConfluence { f, fn_, l, r, r_simp, site, err: None });
    let Call::Recorded(idx) = c else {
        return tc.trace_call(c, k);
    };
    tc.trace_call(c, |tc| {
        let res = k(tc);
        if let Err(crate::monad::base::TCErr::TypeError(d)) = &res {
            let sides = match &d.kind {
                TypeError::UnequalTerms { lhs, rhs, zip, .. } | TypeError::UnequalTypes { lhs, rhs, zip, .. } => {
                    let here = match zip {
                        ConvZip::Floating(fs) => ConvZip::seeks_to_stop(fs) && ConvZip::seek_binders(fs) == 0,
                        ConvZip::Finished { here, binders } => *here && *binders == 0,
                    };
                    here.then(|| (lhs.get(), rhs.get()))
                }
                _ => None,
            };
            let (cp, len) = (tc.env.current_checkpoint, tc.env.context.len());
            let same_context = records(tc)
                .and_then(|e| d.site.checked_sub(1).and_then(|i| e.sites.get(i as usize)))
                .is_some_and(|es| es.site.checkpoint == cp && es.site.context.len() == len);
            if let (Some((a, b)), true) = (sides, same_context) {
                let ea = simp(tc, a);
                let eb = simp(tc, b);
                if let Some(CallRecord::IApplyConfluence { err, .. }) =
                    records(tc).and_then(|e| e.calls.get_mut(idx as usize))
                {
                    *err = Some((ea, eb));
                }
            }
        }
        res
    })
}

/// `localScope` for the printing scope only: while rendering errors, the scope
/// handle `setScope` installs inside `k` is undone after it, as upstream's
/// `checkExpr'` does (`traceCall (CheckExprCall …) $ localScope $ …`), so that
/// the next call records the enclosing scope and not a stale inner one.  The
/// in-scope set the checker reads is left exactly as it was.
#[inline]
pub fn local_display_scope<R>(tc: &mut Tc<'_>, k: impl FnOnce(&mut Tc<'_>) -> TCM<R>) -> TCM<R> {
    if !recording(tc) {
        return k(tc);
    }
    let saved = tc.st.display.as_deref().map(|d| d.current);
    let scope = tc.st.printing.errors.as_deref().map(|e| e.scope.clone());
    let r = k(tc);
    if let (Some(s), Some(d)) = (saved, tc.st.display.as_deref_mut()) {
        d.current = s;
    }
    if let (Some(s), Some(e)) = (scope, tc.st.printing.errors.as_deref_mut()) {
        e.scope = s;
    }
    r
}

/// `setCurrentRange r k` at a place this port has no range of its own for:
/// recorded while rendering errors, nothing otherwise.
#[inline]
pub fn set_range_call<R>(
    tc: &mut Tc<'_>,
    r: impl FnOnce() -> agda_syntax::position::Range,
    k: impl FnOnce(&mut Tc<'_>) -> TCM<R>,
) -> TCM<R> {
    if recording(tc) {
        let c = push_call(tc, CallRecord::SetRange(r()));
        tc.trace_call(c, k)
    } else {
        k(tc)
    }
}

/// The site of an error being raised here, as an index + 1 for
/// [`TypeErrorData::site`]; 0 when not recording.
///
/// `terms` (the compared terms and their type) and the type of the innermost
/// interesting `CheckExprCall` are `instantiateFull`ed now: upstream prints in
/// the state the error was thrown in (`TypeError _ s _`), and the state this
/// port prints in is the final one.
pub fn record_error_site(tc: &mut Tc<'_>, terms: &[TermId]) -> u32 {
    if !recording(tc) {
        return 0;
    }
    let site = current_site(tc);
    let mut inst = Vec::with_capacity(terms.len());
    for &t in terms {
        inst.push(freeze(tc, t));
    }
    // The innermost interesting call, if it is a `CheckExprCall`: its type,
    // and its expression is to be kept.
    let mut frame_ty = None;
    let call = tc.env.call.clone();
    let mut ty = None;
    // The innermost interesting call's own terms, for its frame.
    let mut call_terms: Option<(u32, Vec<TermId>)> = None;
    if let Some(e) = records(tc) {
        if let Some(i) = innermost_recorded(e, call.as_ref()) {
            match e.calls.get(i as usize) {
                Some(CallRecord::CheckExpr { ty: t, .. }) => {
                    ty = Some(*t);
                    e.wanted.insert(i);
                }
                Some(CallRecord::InferExpr { .. }) => {
                    e.wanted.insert(i);
                }
                Some(CallRecord::MetaSolution { a, v, .. }) => call_terms = Some((i, vec![*a, *v])),
                Some(CallRecord::TargetType { inf, exp, .. }) => call_terms = Some((i, vec![*inf, *exp])),
                Some(CallRecord::WithFunctionType { a, .. }) => call_terms = Some((i, vec![*a])),
                Some(CallRecord::DotPattern { v, .. }) => call_terms = Some((i, vec![*v])),
                Some(CallRecord::CheckPattern { ty, .. }) => call_terms = Some((i, vec![*ty])),
                Some(CallRecord::CheckArgs { t0, .. }) => call_terms = Some((i, vec![*t0])),
                _ => {}
            }
        }
    }
    if let Some(ty) = ty {
        frame_ty = Some(freeze(tc, ty.get().term));
    }
    let frame_terms = call_terms.map(|(i, ts)| (i, ts.into_iter().map(|t| freeze(tc, t)).collect()));
    match records(tc) {
        Some(e) => {
            e.sites.push(ErrorSite { site, inst, frame_ty, frame_terms, unif: None });
            e.sites.len() as u32
        }
        None => 0,
    }
}

/// `instantiateFull`, promoted, and whether a metavariable is left in it.
fn freeze(tc: &mut Tc<'_>, t: TermId) -> Option<(TermId, bool)> {
    let v = crate::meta_vars::instantiate_full::instantiate_full(tc, t).ok()?;
    let v = tc.st.terms.promote(v).get();
    let mut ms = Vec::new();
    crate::meta_vars::all_metas_in(tc, v, &mut ms);
    Some((v, !ms.is_empty()))
}

/// `addConstraint`'s `buildClosure`: remember the call and names.
pub fn record_constraint(tc: &mut Tc<'_>, c: ConstraintId) {
    if !recording(tc) {
        return;
    }
    let s = current_site(tc);
    let call = tc.env.call.clone();
    if let Some(e) = records(tc) {
        if let Some(i) = innermost_expr_call(e, call.as_ref()) {
            e.wanted.insert(i);
        }
        e.constraints.insert(c, ConstraintRecord { call, vars: s.vars, scope: s.scope, installed: s.installed });
    }
}

/// `withConstraint`'s `enterClosure`, for the call and the names: run `k`
/// with the constraint's recorded call and naming site.  A constraint
/// recorded before rendering began gets an opaque call, so an error from it
/// prints nothing.
pub fn in_constraint<R>(
    tc: &mut Tc<'_>,
    c: ConstraintId,
    k: impl FnOnce(&mut Tc<'_>) -> TCM<R>,
) -> TCM<R> {
    if !recording(tc) {
        return k(tc);
    }
    let rec = records(tc).and_then(|e| e.constraints.get(&c).cloned());
    let (call, naming) = match rec {
        Some(r) => (r.call, Some((r.vars, r.scope, r.installed))),
        None => {
            if let Some(e) = records(tc) {
                e.unrecorded_constraint = true;
            }
            let m = push_call(tc, CallRecord::Opaque("a constraint from before rendering began"));
            let node = CallNode::new(m, crate::monad::base::CallRange::Unknown, None);
            (Some(Rc::new(node)), Some((None, ScopeId(0), None)))
        }
    };
    let saved = records(tc).map(|e| std::mem::replace(&mut e.naming, naming));
    let r = tc.scoped(|e| e.call = call, k);
    if let (Some(saved), Some(e)) = (saved, records(tc)) {
        e.naming = saved;
    }
    r
}

/* -------------------------------------------------------------------------- */
/* Checking the failed declaration again                                      */
/* -------------------------------------------------------------------------- */

/// What [`render_in_place`] made of one type error.
#[derive(Clone, Debug)]
pub struct RenderedBody {
    /// The error it was asked about, by the envelope fields that identify
    /// one raise: see [`RenderedBody::is_for`].
    call: Option<Rc<CallNode>>,
    range: crate::monad::base::RangeId,
    checkpoint: CheckpointId,
    kind: std::mem::Discriminant<TypeError>,
    /// The body and the error's range ([`render_type_error`]); `None` if the
    /// second check did not end on the same error, or the printers refused.
    pub body: Option<(String, Option<agda_syntax::position::Range>)>,
    /// No body, and the second check woke a constraint it had no record of
    /// ([`ErrorRecords::unrecorded_constraint`]).
    wider: bool,
}

impl RenderedBody {
    /// Is this the rendering of `d`?  The call node is the one allocated
    /// where the error was raised, so pointer equality says "that raise".
    pub fn is_for(&self, d: &TypeErrorData) -> bool {
        let same_call = match (&self.call, &d.call) {
            (Some(a), Some(b)) => Rc::ptr_eq(a, b),
            (None, None) => true,
            _ => false,
        };
        same_call
            && self.range == d.range
            && self.checkpoint == d.checkpoint
            && self.kind == std::mem::discriminant(&d.kind)
    }
}

/// The constructors whose body [`render_type_error`] renders.
fn renders(k: &TypeError) -> bool {
    matches!(
        k,
        TypeError::UnequalTerms { .. }
            | TypeError::UnequalTypes { .. }
            | TypeError::MismatchedProjectionsError(..)
            | TypeError::ShouldBeRecordType(..)
            | TypeError::CannotApply
            | TypeError::SplitError(crate::monad::base::SplitError::UnificationStuck(_))
            | TypeError::InstanceNoCandidate(..)
            | TypeError::VariableIsIrrelevant(_)
            | TypeError::VariableIsErased(_)
            | TypeError::DefinitionIsIrrelevant(_)
            | TypeError::DefinitionIsErased(_)
            | TypeError::NotLeqSort(..)
    )
}

/// Is `e`, the error a declaration has just failed with, one
/// [`render_in_place`] would check the declaration again for?
///
/// A type error whose body is rendered, on a run that prints bodies under
/// options the printers honour, and not while a second check is already
/// running.  Only the innermost declaration that sees the error checks
/// again: an enclosing one finds the error already asked about.  `wider`
/// is for an enclosing declaration that checks more than the inner one did
/// (a mutual block with several members): it asks again if the inner check
/// printed nothing and woke a constraint it had no record of, since a
/// constraint one member left for another is recorded only by a check that
/// covers both.
pub fn renders_in_place(tc: &Tc<'_>, e: &crate::monad::base::TCErr, wider: bool) -> bool {
    let crate::monad::base::TCErr::TypeError(d) = e else {
        return false;
    };
    if !renders(&d.kind) || recording(tc) {
        return false;
    }
    let Some(opts) = tc.st.printing.error_print_opts else {
        return false;
    };
    if printing_as_checked(tc.st, opts).is_err() {
        return false;
    }
    // A batch run that has recorded an error warning reports that warning,
    // not this error (upstream prints the state's warnings first,
    // `Main.hs:462`; the driver takes the first `error:` for the verdict), so
    // the body would not be printed.
    if tc.st.display.as_deref().is_none_or(|d| d.batch)
        && tc.st.warnings().iter().any(|w| crate::monad::state::NON_FATAL_ERROR_WARNINGS.contains(&w.name))
    {
        return false;
    }
    match &tc.st.printing.error_body {
        Some(b) if b.is_for(d) => wider && b.wider,
        _ => true,
    }
}

/// Render the body of `e`, the error a declaration has just failed with, by
/// checking the declaration again with the printing material recorded.
///
/// Called by `rules::decl::undo_on_error` after it has rolled the state back
/// to the declaration's start, so `again` (the same closure) starts from
/// what the first check started from: it mints the same metavariables and
/// raises the same error, this time with a [`PrintSite`] and its call
/// payloads.  The body is rendered in the state that second check failed in
/// (upstream prints an error in the state it was thrown in, `TypeError _ s
/// _`), and the state is then rolled back again.  The result is left in
/// `PrintSites::error_body` for the driver.
///
/// Nothing here can change the verdict: the caller re-raises `e` whatever
/// this does.  A second check that ends differently (another tag, another
/// range, success) prints nothing, and so does a panic in it or in the
/// printers, which is caught.
///
/// The caller asks [`renders_in_place`] first.
///
/// `keep`: the caller keeps the failing state (`rules::decl::render_on_error`,
/// whose declarations upstream leaves as they failed, for `handleErr`'s
/// `computeUnsolvedInfo` to read).  A second check that ended on the same
/// error left that state again, and it is kept; one that did not is rolled
/// back like any other, and the interaction load's highlighting, which would
/// then miss the failed declaration's metavariables, refuses.
///
/// `first_metas`: the meta count the first check failed with.  The body
/// names metas by the numbers the second check gave them, which are the
/// first's (and so upstream's) only if the second started from the same
/// count and minted as many; when the counts disagree, the meta numbers are
/// no longer known to be upstream's ([`TCState::meta_numbers_unsure`]).
/// `first_problems`: the problem supply it failed with, likewise
/// ([`TCState::problem_numbers_unsure`]).
pub fn render_in_place<T>(
    tc: &mut Tc<'_>,
    e: &crate::monad::base::TCErr,
    keep: bool,
    (first_metas, first_problems): (usize, u32),
    again: impl Fn(&mut Tc<'_>) -> TCM<T>,
) {
    let crate::monad::base::TCErr::TypeError(d) = e else {
        return;
    };
    let Some(opts) = tc.st.printing.error_print_opts else {
        return;
    };
    let debug = std::env::var_os("RAGDA_ERROR_DEBUG").is_some();
    let kind = std::mem::discriminant(&d.kind);
    tc.st.printing.error_body = Some(RenderedBody {
        call: d.call.clone(),
        range: d.range,
        checkpoint: d.checkpoint,
        kind,
        body: None,
        wider: false,
    });
    tc.st.printing.errors = Some(Box::new(ErrorRecords {
        top_module: tc.st.printing.top_module,
        scope: tc.st.saved_scope(),
        ..Default::default()
    }));
    // An interaction load: its highlighting log has this declaration's
    // events from the first check, and is not to get them twice.
    let (highlight, shown) = match tc.st.display.as_deref_mut() {
        Some(ds) => (ds.highlight.take(), Some((ds.current, ds.deferred_constraints))),
        None => (None, None),
    };
    let env = tc.env.clone();
    let mark = tc.st.undo_mark();
    let depth = tc.st.journal_depth();
    // The second check and the printers are extra work on a verdict that is
    // already final: a panic in either is caught, silently, and leaves the
    // tag-only form.
    let hook = std::panic::take_hook();
    if !debug {
        std::panic::set_hook(Box::new(|_| {}));
    }
    let range = d.range;
    let mut reproduced = false;
    let body = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| match again(tc) {
        Err(crate::monad::base::TCErr::TypeError(d2))
            if std::mem::discriminant(&d2.kind) == kind
                && tc.st.side.range(d2.range) == tc.st.side.range(range) =>
        {
            reproduced = true;
            if tc.st.meta_count() != first_metas {
                tc.st.meta_numbers_unsure(
                    "the check an error body is printed from made a different number of metas",
                );
            }
            if tc.st.problem_supply() != first_problems {
                tc.st.problem_numbers_unsure(
                    "the check an error body is printed from drew a different number of problem ids",
                );
            }
            render_type_error(tc.st, &d2, opts)
        }
        r => {
            if debug {
                eprintln!(
                    "error_pretty: the second check did not end on the same error: {}",
                    match r {
                        Ok(_) => "it succeeded".to_owned(),
                        Err(e2) => format!("{e2:?}").chars().take(200).collect(),
                    }
                );
            }
            None
        }
    }));
    std::panic::set_hook(hook);
    if body.is_err() {
        // Whatever the panic interrupted: the environment as it was, and the
        // marks taken under ours forgotten.
        tc.env = env;
        tc.st.unwind_journal_depth(depth);
        if debug {
            eprintln!("error_pretty: the second check panicked");
        }
    }
    let kept = keep && reproduced && body.is_ok();
    if kept {
        tc.st.commit(mark);
    } else {
        tc.st.rollback(mark);
    }
    let unrecorded = tc.st.printing.errors.take().is_some_and(|e| e.unrecorded_constraint);
    if let Some(ds) = tc.st.display.as_deref_mut() {
        ds.highlight = highlight;
        if keep && !kept {
            if let Some(log) = ds.highlight.as_deref_mut() {
                log.refuse(
                    "highlighting a failed declaration whose second check (to render the error) \
                     did not end on the same error",
                );
            }
        }
        if let Some((current, deferred)) = shown {
            ds.current = current;
            ds.deferred_constraints = deferred;
        }
    }
    if let Some(slot) = tc.st.printing.error_body.as_mut() {
        match body {
            Ok(Some(b)) => slot.body = Some(b),
            _ => slot.wider = unrecorded,
        }
    }
}

/* -------------------------------------------------------------------------- */
/* Rendering                                                                  */
/* -------------------------------------------------------------------------- */

/// Why rendering gave up.  Never shown to the user; `RAGDA_ERROR_DEBUG`
/// prints it.
type R<T> = Result<T, &'static str>;

fn ni<T>(r: TCM<T>, what: &'static str) -> R<T> {
    match r {
        Ok(v) => Ok(v),
        Err(e) => {
            if std::env::var_os("RAGDA_ERROR_DEBUG").is_some() {
                eprintln!("error_pretty: {what}: {e:?}");
            }
            Err(what)
        }
    }
}

/// The body of `d` (`prettyTCM e` and `prettyTCM (envCall)` under the
/// header), if it is one this module renders, from a run that recorded it.
///
/// Also the error's range (`envRange`), when the call stack says what it
/// is: this port does not track `envRange` on a batch run, so the caller
/// uses it where the first run had none.
pub fn render_type_error(
    st: &mut TCState,
    d: &TypeErrorData,
    opts: PrintOptions,
) -> Option<(String, Option<agda_syntax::position::Range>)> {
    let recs = st.printing.errors.take()?;
    let r = render_with(st, &recs, d, opts);
    st.printing.errors = Some(recs);
    match r {
        Ok(s) => Some(s),
        Err(why) => {
            if std::env::var_os("RAGDA_ERROR_DEBUG").is_some() {
                eprintln!("error_pretty: not rendered: {why}");
            }
            None
        }
    }
}

fn render_with(
    st: &mut TCState,
    recs: &ErrorRecords,
    d: &TypeErrorData,
    opts: PrintOptions,
) -> R<(String, Option<agda_syntax::position::Range>)> {
    let mut ps = PrintState::default();
    printing_as_checked(st, opts)?;
    let body = match &d.kind {
        TypeError::UnequalTerms { cmp, lhs, rhs, ty, zip } => {
            let ty = ty.ok_or("UnequalTerms without a type (a type comparison flattened into terms)")?;
            conversion_error(st, recs, d, opts, &mut ps, *cmp, lhs.get(), rhs.get(), Some(ty.get()), zip)?
        }
        TypeError::UnequalTypes { cmp, lhs, rhs, zip } => {
            conversion_error(st, recs, d, opts, &mut ps, *cmp, lhs.get(), rhs.get(), None, zip)?
        }
        TypeError::MismatchedProjectionsError(f, g) => {
            mismatched_projections(st, recs, d, opts, &mut ps, *f, *g)?
        }
        TypeError::ShouldBeRecordType(_) => should_be_record_type(st, recs, d, opts, &mut ps)?,
        TypeError::CannotApply => cannot_apply(st, recs, d, opts, &mut ps)?,
        TypeError::SplitError(crate::monad::base::SplitError::UnificationStuck(_)) => {
            unification_stuck(st, recs, d, opts, &mut ps)?
        }
        TypeError::InstanceNoCandidate(..) => instance_no_candidate(st, recs, d, opts, &mut ps)?,
        // ```haskell
        // VariableIsIrrelevant x -> fsep $
        //   "Variable" : prettyTCM (nameConcrete x) : pwords "is declared irrelevant, so it cannot be used here"
        // VariableIsErased x -> fsep $
        //   "Variable" : prettyTCM (nameConcrete x) : pwords "is declared erased, so it cannot be used here"
        // ```
        //
        // (`Errors.hs:536-540`.)
        TypeError::VariableIsIrrelevant(x) | TypeError::VariableIsErased(x) => {
            let what = if matches!(d.kind, TypeError::VariableIsIrrelevant(_)) { "irrelevant" } else { "erased" };
            let mut ws = vec![text("Variable"), text(agda_utils::resolve(*x).to_string())];
            ws.extend(pwords(&format!("is declared {what}, so it cannot be used here")));
            fsep(ws)
        }
        // ```haskell
        // DefinitionIsIrrelevant x -> fsep $
        //   "Identifier" : prettyTCM x : pwords "is declared irrelevant, so it cannot be used here"
        // DefinitionIsErased x -> fsep $
        //   "Identifier" : prettyTCM x : pwords "is declared erased, so it cannot be used here"
        // ```
        //
        // (`Errors.hs:525-529`.)
        TypeError::DefinitionIsIrrelevant(q) | TypeError::DefinitionIsErased(q) => {
            let what = if matches!(d.kind, TypeError::DefinitionIsIrrelevant(_)) { "irrelevant" } else { "erased" };
            let es = error_site(st, recs, d)?;
            let env = site_env(st, recs.top_module, &es.site, 0, &mut ps)?;
            let mut ws = vec![text("Identifier"), qname_doc(st, &env, opts, &mut ps, *q)?];
            ws.extend(pwords(&format!("is declared {what}, so it cannot be used here")));
            fsep(ws)
        }
        // ```haskell
        // NotLeqSort s1 s2 -> fsep $
        //   [prettyTCM s1] ++ pwords "is not less or equal than" ++ [prettyTCM s2]
        // ```
        //
        // (`Errors.hs:567`), the two sorts as of the throw.
        TypeError::NotLeqSort(..) => {
            let es = error_site(st, recs, d)?;
            let term = |i: usize| -> R<TermId> {
                match es.inst.get(i).copied().flatten() {
                    Some((t, false)) => Ok(t),
                    Some((_, true)) => Err("a metavariable in a sort"),
                    None => Err("a sort that did not instantiate"),
                }
            };
            let (a, b) = (term(0)?, term(1)?);
            let env = site_env(st, recs.top_module, &es.site, 0, &mut ps)?;
            let mut ws = vec![pretty_term_scope_prec(st, &env, opts, &mut ps, a)?];
            ws.extend(pwords("is not less or equal than"));
            ws.push(pretty_term_scope_prec(st, &env, opts, &mut ps, b)?);
            fsep(ws)
        }
        _ => return Err("not a constructor this module renders"),
    };
    let es = error_site(st, recs, d)?;
    let frame_ty = es.frame_ty.flatten().map(|(t, _)| t);
    let frame_terms = es.frame_terms.clone();
    // `maybeDropCall` drops a `CheckIApplyConfluence` call only for a
    // `ConversionError_`.
    let conversion = matches!(d.kind, TypeError::UnequalTerms { .. } | TypeError::UnequalTypes { .. });
    let (frame, range) =
        call_frame(st, recs, d.call.as_ref(), frame_ty, frame_terms.as_ref(), conversion, &es.site, opts, &mut ps)?;
    one_spelling(&ps)?;
    Ok((render_noted(&vcat([body, frame])), range))
}

/// ```haskell
/// UnificationStuck b c tel cIxs gIxs errs
///   | length cIxs /= length gIxs -> __IMPOSSIBLE__
///   | otherwise                  -> vcat . concat $
///     [ [ fsep . concat $
///         [ pwords "I'm not sure if there should be a case for the constructor"
///         , [prettyTCM c <> ","]
///         , pwords "because I get stuck when trying to solve the following"
///         , pwords "unification problems (inferred index ≟ expected index):"
///         ]
///       ]
///     , zipWith prEq cIxs gIxs
///     , if null errs then [] else
///         (fsep $ [ "Possible", pluralS errs "reason" ] ++ pwords "why unification failed:")
///         : map (nest 2 . prettyTCM) errs
///     ]
///   where
///     prEq cIx gIx = addContext tel $ nest 2 $ hsep [ pr cIx , "≟" , pr gIx ]
///     pr arg = prettyRelevance arg . prettyHiding arg id <$> prettyTCM (unArg arg)
/// ```
///
/// (`Errors.hs:2085`).
fn unification_stuck(
    st: &mut TCState,
    recs: &ErrorRecords,
    d: &TypeErrorData,
    opts: PrintOptions,
    ps: &mut PrintState,
) -> R<Doc> {
    let es = error_site(st, recs, d)?;
    let u = es.unif.clone().ok_or("a UnificationStuck with no payload recorded")?;
    let env0 = site_env(st, recs.top_module, &es.site, 0, ps)?;
    let c = qname_doc(st, &env0, opts, ps, u.con)?;
    let mut head = pwords("I'm not sure if there should be a case for the constructor");
    head.push(c.beside(text(",")));
    head.extend(pwords("because I get stuck when trying to solve the following"));
    head.extend(pwords("unification problems (inferred index ≟ expected index):"));
    let mut lines = vec![fsep(head)];
    let env = tel_env(st, recs.top_module, &u.site, u.binders, ps)?;
    let pr = |st: &mut TCState, ps: &mut PrintState, (info, t): &(agda_syntax::common::ArgInfo, Option<(TermId, bool)>)| -> R<Doc> {
        let t = unfrozen(*t)?;
        let dt = pretty_lhs_term(st, &env, opts, ps, t)?;
        Ok(agda_syntax::common::pretty_relevance(
            info,
            agda_syntax::common::pretty_hiding(info, |x| x, dt),
        ))
    };
    for (ci, gi) in u.cixs.iter().zip(u.gixs.iter()) {
        let dc = pr(st, ps, ci)?;
        let dg = pr(st, ps, gi)?;
        lines.push(nest(2, agda_syntax::common::pretty::hsep([dc, text("≟"), dg])));
    }
    if !u.errs.is_empty() {
        let mut ws = vec![text("Possible"), agda_syntax::common::pretty::plural_s(u.errs.len(), text("reason"))];
        ws.extend(pwords("why unification failed:"));
        lines.push(fsep(ws));
        for f in &u.errs {
            lines.push(nest(2, unif_failure_doc(st, recs, f, opts, ps)?));
        }
    }
    Ok(vcat(lines))
}

/// ```haskell
/// InstanceNoCandidate t errs -> vcat $
///   [ fsep $ pwords "No instance of type" ++ [prettyTCM t] ++ pwords "was found in scope."
///   , vcat $ map prCand errs ]
/// ```
///
/// (`Errors.hs:1303`), for `errs = []` only: the site is recorded only then
/// (`instance_arguments`), so a ruled-out candidate refuses here.
fn instance_no_candidate(
    st: &mut TCState,
    recs: &ErrorRecords,
    d: &TypeErrorData,
    opts: PrintOptions,
    ps: &mut PrintState,
) -> R<Doc> {
    let es = error_site(st, recs, d)?;
    let t = es.inst.first().copied().flatten().map(|(t, _)| t).ok_or("a term that did not instantiate")?;
    let env = site_env(st, recs.top_module, &es.site, 0, ps)?;
    let dt = pretty_term_scope_prec(st, &env, opts, ps, t)?;
    let mut ws = pwords("No instance of type");
    ws.push(dt);
    ws.extend(pwords("was found in scope."));
    Ok(fsep(ws))
}

/// `instance PrettyTCM UnificationFailure` (`Errors.hs:2141`):
///
/// ```haskell
/// UnifyIndicesNotVars tel a u v ixs -> addContext tel $ fsep $
///   pwords "Cannot apply injectivity to the equation" ++ [prettyTCM u] ++
///   pwords "=" ++ [prettyTCM v] ++ pwords "of type" ++ [prettyTCM a] ++
///   pwords "because I cannot generalize over the indices" ++
///   [prettyList (map prettyTCM ixs) <> "."]
/// UnifyReflexiveEq tel a u -> addContext tel $ fsep $
///   pwords "Cannot eliminate reflexive equation" ++ [prettyTCM u] ++
///   pwords "=" ++ [prettyTCM u] ++ pwords "of type" ++ [prettyTCM a] ++
///   pwords "because K has been disabled."
/// UnifyRecursiveEq tel a i u -> addContext tel $ fsep $
///   pwords "Cannot solve variable " ++ [prettyTCM (var i)] ++
///   pwords " of type " ++ [prettyTCM a] ++
///   pwords " with solution " ++ [prettyTCM u] ++
///   pwords " because the variable occurs in the solution," ++
///   pwords " or in the type of one of the variables in the solution."
/// ```
fn unif_failure_doc(
    st: &mut TCState,
    recs: &ErrorRecords,
    f: &UnifFailure,
    opts: PrintOptions,
    ps: &mut PrintState,
) -> R<Doc> {
    let env = tel_env(st, recs.top_module, &f.site, f.binders, ps)?;
    let ts: Vec<TermId> = f.terms.iter().map(|t| unfrozen(*t)).collect::<R<_>>()?;
    let p = |st: &mut TCState, ps: &mut PrintState, t: TermId| pretty_lhs_term(st, &env, opts, ps, t);
    let ws = match f.kind {
        UnifFailureKind::ReflexiveEq => {
            let mut ws = pwords("Cannot eliminate reflexive equation");
            ws.push(p(st, ps, ts[1])?);
            ws.extend(pwords("="));
            ws.push(p(st, ps, ts[1])?);
            ws.extend(pwords("of type"));
            ws.push(p(st, ps, ts[0])?);
            ws.extend(pwords("because K has been disabled."));
            ws
        }
        UnifFailureKind::IndicesNotVars => {
            let mut ws = pwords("Cannot apply injectivity to the equation");
            ws.push(p(st, ps, ts[1])?);
            ws.extend(pwords("="));
            ws.push(p(st, ps, ts[2])?);
            ws.extend(pwords("of type"));
            ws.push(p(st, ps, ts[0])?);
            ws.extend(pwords("because I cannot generalize over the indices"));
            let mut ixs = Vec::new();
            for t in &ts[3..] {
                ixs.push(p(st, ps, *t)?);
            }
            let l = agda_syntax::common::pretty::brackets(fsep(agda_syntax::common::pretty::punctuate(text(","), ixs)));
            ws.push(l.beside(text(".")));
            ws
        }
        UnifFailureKind::RecursiveEq => {
            let mut ws = pwords("Cannot solve variable");
            ws.push(p(st, ps, ts[1])?);
            ws.extend(pwords("of type"));
            ws.push(p(st, ps, ts[0])?);
            ws.extend(pwords("with solution"));
            ws.push(p(st, ps, ts[2])?);
            ws.extend(pwords("because the variable occurs in the solution,"));
            ws.extend(pwords("or in the type of one of the variables in the solution."));
            ws
        }
    };
    Ok(fsep(ws))
}

/// `prettyTCM v` of a term the left-hand side checker holds (a split's
/// indices and types, a unification problem's terms), printed under
/// `addContext tel`.  Refused under `--show-implicit` when `v` mentions a
/// name with a display form: under the added telescope this port opened
/// `module E = Eq x`'s form for `Eq._≡_ {A} x` where upstream printed the
/// original (`test/Fail/WithoutK9`: `_≡_ {A} x x` upstream, `E._≡_ x`
/// here), and why is not known.  Without the option the forms print as
/// upstream's (`test/Fail/Issue1427b`).
fn pretty_lhs_term(st: &mut TCState, env: &SiteEnv, opts: PrintOptions, ps: &mut PrintState, v: TermId) -> R<Doc> {
    let mut names = Vec::new();
    printable_(st, v, &mut names)?;
    if opts.show_implicit && names.iter().any(|q| st.pragma_display.forms.get(q).is_some_and(|fs| !fs.is_empty())) {
        return Err("a name with a module application's display form under an added telescope");
    }
    pretty_term_scope_prec(st, env, opts, ps, v)
}

/// A term frozen by [`freeze`]: refused if it did not instantiate or still
/// has a metavariable (whose solution a later rollback may have undone).
fn unfrozen(t: Option<(TermId, bool)>) -> R<TermId> {
    match t {
        Some((t, false)) => Ok(t),
        _ => Err("a frozen term with a metavariable"),
    }
}

/// `addContext tel` at `site`, whose `binders` innermost entries are `tel`:
/// the names `underAbstractionAbs'` gives them (`realName`, which makes a
/// nameless binder `x`).
fn tel_env(
    st: &mut TCState,
    top_module: Option<ModuleId>,
    site: &PrintSite,
    binders: u32,
    ps: &mut PrintState,
) -> R<SiteEnv> {
    let entries = site.context.entries_inner_first();
    for e in entries.iter().take(binders as usize) {
        let s = agda_utils::resolve(e.name).to_string();
        if s.starts_with('.') {
            return Err("a telescope binder with a name the checker made up");
        }
    }
    let mut env = site_env_(st, top_module, site, binders, true, ps)?;
    env.unchecked = binders;
    Ok(env)
}

/// `prettyA p` of a pattern: `toConcrete` (not `bindToConcrete`) at the
/// scope's precedence.
fn a2c_pattern(st: &TCState, env: &SiteEnv, opts: PrintOptions, ps: &mut PrintState, p: &a::Pattern) -> R<Doc> {
    let mut a2c = AbsToCon::make_env(
        env.scope.clone(),
        env.taken.clone(),
        a2c_builtins_of(st),
        opts.unicode,
        &mut ps.concrete_names,
    );
    a2c.def_site_files = crate::interaction::abs_to_con::message_def_site_files();
    if opts.print_pattern_synonyms {
        a2c.set_pattern_syns(&st.pattern_syns);
    }
    a2c.hidden_argument_puns = opts.hidden_argument_puns;
    a2c.refuse_metas = !metas_numbered(st);
    a2c.meta_base = crate::interaction::goals::meta_number_base(st);
    Ok(ni(a2c.pattern_at_scope(p), "abstractToConcrete of a pattern")?.pretty())
}

/// ```haskell
/// MismatchedProjectionsError left right -> fsep $
///   pwords "The projections" ++ [prettyTCM left] ++
///   pwords "and" ++ [prettyTCM right] ++
///   pwords "do not match"
/// ```
///
/// (`Errors.hs:1555`), with `prettyTCM q = pretty <$> abstractToConcrete_ q`
/// (`Pretty.hs:330`) in the scope of the error's site.
fn mismatched_projections(
    st: &mut TCState,
    recs: &ErrorRecords,
    d: &TypeErrorData,
    opts: PrintOptions,
    ps: &mut PrintState,
    f: crate::syntax_internal::QNameId,
    g: crate::syntax_internal::QNameId,
) -> R<Doc> {
    let es = error_site(st, recs, d)?;
    let env = site_env(st, recs.top_module, &es.site, 0, ps)?;
    let mut a2c = AbsToCon::make_env(
        env.scope.clone(),
        env.taken.clone(),
        a2c_builtins_of(st),
        opts.unicode,
        &mut ps.concrete_names,
    );
    a2c.def_site_files = crate::interaction::abs_to_con::message_def_site_files();
    let mut name = |q: crate::syntax_internal::QNameId| -> R<Doc> {
        let x = st.terms.qname(q).clone();
        let c = ni(
            a2c.lookup_qname(agda_syntax::scope::base::AllowAmbiguousNames::AmbiguousConProjs, &x),
            "abstractToConcrete of a projection name",
        )?;
        Ok(c.pretty())
    };
    let mut ws = pwords("The projections");
    ws.push(name(f)?);
    ws.extend(pwords("and"));
    ws.push(name(g)?);
    ws.extend(pwords("do not match"));
    Ok(fsep(ws))
}

/// ```haskell
/// ShouldBeRecordType t -> fsep $
///   pwords "Expected non-abstract record type, found " ++ [prettyTCM t]
/// ```
///
/// (`Errors.hs:287`), `t` as of the throw, at the error's site.  Only a
/// raise that records its site (`rules::record::should_be_record_type`)
/// is printed; the others have none and refuse.
fn should_be_record_type(
    st: &mut TCState,
    recs: &ErrorRecords,
    d: &TypeErrorData,
    opts: PrintOptions,
    ps: &mut PrintState,
) -> R<Doc> {
    let es = error_site(st, recs, d)?;
    let env = site_env(st, recs.top_module, &es.site, 0, ps)?;
    let t = es.inst.first().copied().flatten().map(|(t, _)| t).ok_or("a term that did not instantiate")?;
    let dt = pretty_term_scope_prec(st, &env, opts, ps, t)?;
    let mut ws = pwords("Expected non-abstract record type, found");
    ws.push(dt);
    Ok(fsep(ws))
}

/// ```haskell
/// CannotApply e t -> sep
///   [ "Expression used as function but does not have function type:"
///   , nest 2 $ "expr:" <+> prettyA e
///   , nest 2 $ "type:" <+> prettyTCM t
///   ]
/// ```
///
/// (`Errors.hs:446`), raised by `checkArgumentsE'`'s `shouldBePi`
/// (`Rules/Application.hs:678`) with the step's `sFun` and its type as
/// `ifBlocked` reduced it: `e` is the [`CallRecord::CheckArgs`] frame's
/// function, the error's innermost call, and `t` the type recorded at the
/// throw.
fn cannot_apply(
    st: &mut TCState,
    recs: &ErrorRecords,
    d: &TypeErrorData,
    opts: PrintOptions,
    ps: &mut PrintState,
) -> R<Doc> {
    let es = error_site(st, recs, d)?;
    let i = innermost_recorded(recs, d.call.as_ref()).ok_or("no call recorded")?;
    let Some(CallRecord::CheckArgs { fun, .. }) = recs.calls.get(i as usize) else {
        return Err("a CannotApply raised outside its CheckArguments step");
    };
    let env = site_env(st, recs.top_module, &es.site, 0, ps)?;
    no_inserted_lambda(fun)?;
    let de = a2c_at(st, &env, opts, ps, fun)?;
    let t = es.inst.first().copied().flatten().map(|(t, _)| t).ok_or("a term that did not instantiate")?;
    let dt = pretty_term_scope_prec(st, &env, opts, ps, t)?;
    Ok(sep([
        text("Expression used as function but does not have function type:"),
        nest(2, text("expr:").beside_sp(de)),
        nest(2, text("type:").beside_sp(dt)),
    ]))
}

/// May a printed body name a non-interaction metavariable by its number?
/// Only while the loaded module's numbering is known to be upstream's
/// ([`TCState::meta_numbers_in_sync`]); a meta of the import cone never
/// ([`crate::interaction::goals::meta_number_printable`]).
fn metas_numbered(st: &TCState) -> bool {
    st.meta_numbers_in_sync()
}

/// One variable, one spelling: upstream's `stConcreteNames` makes a name
/// print the same at every site of one message.  A name this printer
/// spelled two ways means its sites disagree on what is in scope.
fn one_spelling(ps: &PrintState) -> R<()> {
    for ys in ps.concrete_names.values() {
        if ys.iter().any(|y| y.to_raw_name() != ys[0].to_raw_name()) {
            return Err("a variable spelled two ways");
        }
    }
    Ok(())
}

/// `CheckClause t cl` (`Pretty/Call.hs:47`), printed in the closure the call
/// was traced in (`site`):
///
/// ```haskell
/// fsep $ pwords "when checking that the clause"
///     ++ [prettyA cl] ++ pwords "has type" ++ [prettyTCM t]
/// ```
///
/// For a warning raised under the call, in the scope of that site
/// (`crate::warning_pretty`).  `top_module` is the file's top-level module;
/// as for an error, nothing is printed inside a submodule, under a
/// non-default printing option or `--cubical`, or for a type or clause the
/// printers refuse.
pub fn clause_frame(
    st: &mut TCState,
    top_module: Option<ModuleId>,
    site: &PrintSite,
    cl: &a::SpineClause,
    t: TermId,
    opts: PrintOptions,
) -> Result<String, &'static str> {
    printing_as_checked(st, opts)?;
    let mut ps = PrintState::default();
    let env = site_env(st, top_module, site, 0, &mut ps)?;
    // `prettyA cl`: `abstractToConcrete_`, then `vcat` of the declarations.
    let dcl = {
        let mut a2c = AbsToCon::make_env(
            env.scope.clone(),
            env.taken.clone(),
            a2c_builtins_of(st),
            opts.unicode,
            &mut ps.concrete_names,
        );
        a2c.def_site_files = crate::interaction::abs_to_con::message_def_site_files();
        if opts.print_pattern_synonyms {
        a2c.set_pattern_syns(&st.pattern_syns);
    }
        a2c.hidden_argument_puns = opts.hidden_argument_puns;
        a2c.refuse_metas = !metas_numbered(st);
        a2c.meta_base = crate::interaction::goals::meta_number_base(st);
        let ds = ni(a2c.spine_clause(cl), "abstractToConcrete of the clause")?;
        vcat(ds.iter().map(Pretty::pretty))
    };
    // `prettyTCM t` in the state the warning is raised in.
    let (t, metas) = freeze(&mut Tc::new(st), t).ok_or("the clause's type did not instantiate")?;
    if metas && !metas_numbered(st) {
        return Err("a metavariable in the clause's type");
    }
    let dt = pretty_term(st, &env, opts, &mut ps, t)?;
    one_spelling(&ps)?;
    let mut ws = pwords("when checking that the clause");
    ws.push(dcl);
    ws.extend(pwords("has type"));
    ws.push(dt);
    Ok(render_noted(&fsep(ws)))
}

/// `CheckLHS lhs` (`Pretty/Call.hs:58`), printed in the closure the call was
/// traced in (`site`, the one `CheckClause` was traced in: `checkClause`
/// enters no context between the two):
///
/// ```haskell
/// CheckLHS lhs -> vcat $
///   [ fsep $ pwords "when checking the clause left hand side"
///   , prettyA $ lhs { A.spLhsInfo = (A.spLhsInfo lhs) { A.lhsEllipsis = NoEllipsis } }
///   ]
/// ```
///
/// For a warning raised under the call (`crate::warning_pretty`); refused
/// where [`clause_frame`] is.
pub fn lhs_frame(
    st: &mut TCState,
    top_module: Option<ModuleId>,
    site: &PrintSite,
    lhs: &a::SpineLHS,
    opts: PrintOptions,
) -> Result<String, &'static str> {
    printing_as_checked(st, opts)?;
    let mut ps = PrintState::default();
    let d = lhs_frame_doc(st, top_module, site, lhs, opts, &mut ps)?;
    one_spelling(&ps)?;
    Ok(render_noted(&d))
}

/// [`lhs_frame`]'s document, printed with `ps`.
fn lhs_frame_doc(
    st: &mut TCState,
    top_module: Option<ModuleId>,
    site: &PrintSite,
    lhs: &a::SpineLHS,
    opts: PrintOptions,
    ps: &mut PrintState,
) -> R<Doc> {
    let env = site_env(st, top_module, site, 0, ps)?;
    let dlhs = {
        let mut a2c = AbsToCon::make_env(
            env.scope.clone(),
            env.taken.clone(),
            a2c_builtins_of(st),
            opts.unicode,
            &mut ps.concrete_names,
        );
        a2c.def_site_files = crate::interaction::abs_to_con::message_def_site_files();
        if opts.print_pattern_synonyms {
        a2c.set_pattern_syns(&st.pattern_syns);
    }
        a2c.hidden_argument_puns = opts.hidden_argument_puns;
        a2c.refuse_metas = !metas_numbered(st);
        a2c.meta_base = crate::interaction::goals::meta_number_base(st);
        // `toConcrete (A.SpineLHS …)` is `C.LHS p [] []`, which prints as `p`.
        ni(a2c.lhs(&lhs.def_name, &lhs.pats), "abstractToConcrete of the left-hand side")?.pretty()
    };
    Ok(vcat([fsep(pwords("when checking the clause left hand side")), dlhs]))
}

/// Are the printers checked against the goldens under these options?
///
/// `--show-implicit`, `--show-irrelevant`, `--no-postfix-projections`,
/// `--no-unicode` and `--cubical` are not refused here: with each, the
/// `test/Fail` cases whose bodies print exactly by default were rerun with
/// the option added, against `agda` with the same option, and every body
/// this port printed matched (what `reify` cannot do under them it refuses
/// itself, e.g. a parameterised constructor under `--show-implicit`); the
/// `--cubical` cases of the corpus and errors raised in the cubical library
/// were compared too.  What is still refused is what was not measured:
/// `--show-identity-substitutions` (which changes how metas print) and
/// `--no-show-generalized`.
///
/// `--[no-]print-pattern-synonyms` is not here: its one reader upstream is
/// `foldPatternSynonyms` in AbstractToConcrete's `makeEnv`
/// (AbstractToConcrete.hs:225), which `a2c_at` honours through
/// `set_pattern_syns`.  Gating it lost the whole error body *and* its
/// location for every library that sets it (TypeTopology's flags do:
/// UF.Base printed a bare `error: [UnequalTerms]`).
pub(crate) fn printing_as_checked(_st: &TCState, opts: PrintOptions) -> R<()> {
    let d0 = PrintOptions::default();
    if opts.show_generalized != d0.show_generalized
        || opts.show_identity_substitutions != d0.show_identity_substitutions
    {
        return Err("a non-default printing option");
    }
    Ok(())
}

/// The error's [`ErrorSite`], if printing from it is printing in the state
/// the error was thrown in: nothing was rolled back since, or nothing it
/// prints mentions a metavariable (whose solution a rollback may have undone,
/// or whose slot a later meta may have taken).
fn error_site<'r>(st: &TCState, recs: &'r ErrorRecords, d: &TypeErrorData) -> R<&'r ErrorSite> {
    let es = d
        .site
        .checked_sub(1)
        .and_then(|i| recs.sites.get(i as usize))
        .ok_or("no site recorded for the error")?;
    if es.site.rollbacks != st.rollback_count() {
        let metas = es
            .inst
            .iter()
            .chain(es.frame_ty.iter())
            .chain(es.frame_terms.iter().flat_map(|(_, ts)| ts.iter()))
            .any(|t| t.is_none_or(|(_, m)| m));
        if metas {
            return Err("a rollback since the error was raised, and a metavariable it prints");
        }
    }
    Ok(es)
}

/// What printing at a [`PrintSite`] needs.
struct SiteEnv {
    site: PrintSite,
    scope: Rc<ScopeInfo>,
    ctx: Vec<AName>,
    /// `eLetBindings`' user-written bindings `tryReifyAsLetBinding` folds
    /// to: each value in the whole context [`SiteEnv::ctx`], with its name.
    let_folds: Vec<(TermId, AName)>,
    /// `makeEnv`'s `takenVarNames`: the context's names and every let's
    /// (`getContextNames' ++ Map.keys eLetBindings`).
    taken: Vec<AName>,
    /// The innermost entries of [`SiteEnv::ctx`] that the site's checkpoint
    /// does not cover ([`tel_site`]).
    unchecked: u32,
}

/// `binders` innermost context entries are binders the conversion checker
/// added with a `String` name (see [`ConvZip::seek_binders`]); they have no
/// elaborator name and are printed with the fresh, not-in-scope name upstream's
/// `addContext (String, Dom Type)` gives them.
fn site_env(
    st: &mut TCState,
    top_module: Option<ModuleId>,
    site: &PrintSite,
    binders: u32,
    ps: &mut PrintState,
) -> R<SiteEnv> {
    site_env_(st, top_module, site, binders, false, ps)
}

/// [`site_env`]; `real_names` names a nameless binder `x`, as
/// `underAbstractionAbs'`'s `realName` does for `addContext tel`.
fn site_env_(
    st: &mut TCState,
    top_module: Option<ModuleId>,
    site: &PrintSite,
    binders: u32,
    real_names: bool,
    ps: &mut PrintState,
) -> R<SiteEnv> {
    // Inside a submodule (a `where` block, a record module, a module) upstream
    // drops the module's parameters from the arguments of the names it
    // defines (`getDefFreeVars`), which `Reifier::module_free_vars` does
    // (`getModuleFreeVars`, `Rules/Decl.hs`), under the site's current
    // module.  This used to refuse a submodule outright, because a record
    // module's own value printed as `r .a` for agda's `a`
    // (`test/Fail/Issue2868`); that value is now `RecordSelf` (below), and
    // the Fail corpus's transcripts, compared word for word with and without
    // the refusal, gained eight exact matches and lost none.
    let _ = top_module;
    let scope = st
        .display
        .as_deref()
        .filter(|d| !d.batch)
        .and_then(|d| d.scope(site.scope))
        .cloned()
        .or_else(|| {
            let s = site.installed.as_ref()?;
            match &s.1 {
                Some(whole) => Some(whole.clone()),
                None => st.whole_scope_of(s.2, s.0.as_ref()?),
            }
        })
        .ok_or("no scope recorded at the site")?;
    // `everythingInScope` looks the current module and its parents up, and
    // a slim snapshot (`ScopeOptions::slim_snapshots`) has none of them.
    let has = |m: &agda_syntax::abstract_syntax::name::ModuleName| scope.modules.get(m).is_some();
    if !has(&scope.current) || !scope.modules.get(&scope.current).is_some_and(|s| s.parents.iter().all(has)) {
        return Err("a slim scope snapshot");
    }
    // `eLetBindings`, which upstream keeps beside the context: their values
    // fold back to their names (`tryReifyAsLetBinding`, below), and their
    // names are taken.
    let lets = ni(
        crate::interaction::goals::lets_of(st, &site.vars, &scope),
        "the let bindings of the context",
    )?;
    let mut entries = site.context.entries_inner_first();
    entries.reverse();
    let names: Vec<agda_utils::Symbol> = entries.iter().map(|e| e.name).collect();
    let outer = names
        .len()
        .checked_sub(binders as usize)
        .ok_or("fewer context entries than conversion binders")?;
    let (mut ctx, aligned) = context_names(&scope, &site.vars, &names[..outer], ps);
    // A let's value is in the stack's context, which is the context only
    // when the two line up entry for entry (as for a goal, `meta_env`).
    if !lets.is_empty() && !aligned {
        return Err("a let binding in a context that does not line up with the elaborator's names");
    }
    // Whether a let folds is its origin (`UserWritten`), which the scope's
    // binding source and the elaborator's flag must agree on: a binding
    // the two disagree about (a telescope pattern's variable,
    // `test/Fail/TelescopePatternEta`) is not known to fold as upstream's.
    if lets.iter().any(|l| l.user_written == l.inserted) {
        return Err("a let binding whose origin is not known");
    }
    // Which outer entries carry no elaborator name (a binder the checker
    // inserted): made the same fresh name at every site, below.
    let unnamed: Vec<bool> = if aligned {
        let mut stack: Vec<bool> = Vec::new();
        let mut cur = site.vars.clone();
        while let Some(n) = cur {
            if let crate::rules::VarEntry::Bound { name, .. } = &n.entry {
                stack.push(name.is_none());
            }
            cur = n.parent.clone();
        }
        stack.reverse();
        stack
    } else {
        // The stack does not line up entry for entry (the checker extended
        // the context with binders of its own, `addContext (String, Dom
        // Type)` upstream, e.g. `checkIApplyConfluence`'s `addContext
        // clTel`): match it by level, the unmatched levels being those
        // binders.
        let (c, elab) = crate::interaction::goals::context_names_by_level(&scope, &site.vars, &names[..outer], ps)
            .ok_or("the context does not line up with the elaborator's names")?;
        ctx = c;
        elab.iter().map(|b| !b).collect()
    };
    for e in &names[outer..] {
        let mut s = agda_utils::resolve(*e).to_string();
        if real_names && (s.is_empty() || s == "_") {
            s = "x".to_string();
        }
        let mut x = ps.supply.fresh_name(agda_syntax::position::Range::None, &s);
        x.map_concrete(agda_syntax::concrete::name::LensInScope::set_not_in_scope);
        ctx.push(x);
    }
    // A binder the checker inserted (no elaborator name) got a fresh name;
    // make it the same fresh name at every site.
    for (i, e) in entries[..outer].iter().enumerate() {
        if unnamed[i] {
            let x = ps.binder_names.entry((e.dom, e.name)).or_insert_with(|| ctx[i].clone());
            ctx[i] = x.clone();
        }
    }
    // `shouldHide`'s `nameIsRecordName`: the record value of a record
    // module's context is `RecordSelf`, so `isSelf` recognises it and a
    // projection of it prints as the field (`Issue2868`).
    for (i, e) in entries[..outer].iter().enumerate() {
        let dom = *st.terms.dom(e.dom);
        if st.terms.arg_info(dom.info).origin == agda_syntax::common::Origin::RecordSelf {
            ctx[i].is_record_name = true;
        }
    }
    // The conversion checker's binders are inside the lets: raise past them.
    let let_folds = lets
        .iter()
        // `LetBinding _ UserWritten body _`, `not $ isNoName name`.
        .filter(|l| {
            l.user_written
                && !matches!(l.name.concrete, agda_syntax::concrete::name::Name::NoName { .. })
                && l.name.concrete.to_raw_name() != "_"
        })
        .map(|l| {
            let v = crate::substitute::raise(&mut st.terms, crate::syntax_internal::Tier::Scratch, binders, l.value);
            (st.terms.promote(v).get(), l.name.clone())
        })
        .collect();
    let mut taken = ctx.clone();
    taken.extend(lets.iter().map(|l| l.name.clone()));
    Ok(SiteEnv { site: site.clone(), scope, ctx, let_folds, taken, unchecked: 0 })
}

/// Is `v` something the reifier prints the way upstream does, as far as this
/// port can tell?  Measured against the `test/Fail` goldens, each refusal
/// here is a class that printed differently:
///
/// * a name with a `defDisplay` this port does not read, an extended lambda, a `with`-function, a generalisation telescope field,
///   a name `_` or a musical `♯-` name: upstream prints these through
///   display forms or with names this port does not generate.
///
/// A binder named `_` (dependent `Pi` or `λ`) is refused only where it is
/// printed ([`reify_at`]): this port names some binders `_` where upstream
/// has a name, but one inside an argument that is not shown never reaches
/// the output.  What refusing it everywhere had been hiding in the cubical
/// library, a `transp` at a data type, is [`stuck_data_transp`].
fn printable(st: &TCState, site: &PrintSite, v: TermId) -> R<()> {
    let _ = site;
    let mut names: Vec<crate::syntax_internal::QNameId> = Vec::new();
    printable_(st, v, &mut names)
}

fn printable_(st: &TCState, v: TermId, names: &mut Vec<crate::syntax_internal::QNameId>) -> R<()> {
    let t = &st.terms;
    let names = std::cell::RefCell::new(names);
    let name_ok = |q: crate::syntax_internal::QNameId| -> R<()> {
        names.borrow_mut().push(q);
        let qn = t.qname(q);
        let s = qn.name.to_string();
        // A name starting with `.` is one the checker made up (an extended
        // lambda, a generalisation field), which upstream prints otherwise.
        // A `♯-i` of `checkSharpApplication`'s is spelled as upstream's
        // (`rules::coinduction`); a `♯` name otherwise is not.
        let sharp_i = s.strip_prefix("♯-").is_some_and(|i| !i.is_empty() && i.bytes().all(|b| b.is_ascii_digit()));
        if s == "_" || (s.starts_with('♯') && !sharp_i) || s.starts_with('.') || s.contains("generalizedField") || s.contains("GeneralizeTel") {
            return Err("a name upstream prints differently");
        }
        if let Some(d) = st.def_id(q).and_then(|d| st.definition(d)) {
            // A module-application copy prints as itself, its originals
            // through the forms `addDisplayForms` made (`reifyDisplayForm`).
            if !d.display.is_empty() {
                return Err("a name with a display form");
            }
            if let crate::monad::state::Defn::Function(f) = &d.the_def {
                if f.ext_lam.is_some() || f.with.is_some() {
                    return Err("an extended lambda or a with-function");
                }
            }
        }
        Ok(())
    };
    let mut seen: rustc_hash::FxHashSet<u32> = rustc_hash::FxHashSet::default();
    let mut work: Vec<TermId> = vec![v];
    while let Some(u) = work.pop() {
        if !seen.insert(u.raw()) {
            continue;
        }
        let elims = |es: &[crate::syntax_internal::Elim], work: &mut Vec<TermId>| -> R<()> {
            for e in es {
                match *e {
                    crate::syntax_internal::Elim::Apply(_, a) => work.push(a),
                    crate::syntax_internal::Elim::Proj(_, q) => name_ok(q)?,
                    crate::syntax_internal::Elim::IApply(x, y, r) => work.extend([x, y, r]),
                }
            }
            Ok(())
        };
        match t.term(u) {
            // A generalised variable, `Var n (Proj _ p : es)` with `p` a
            // `.generalizedField-`, prints as the variable's own name
            // (`reifyTerm`'s hack, `InternalToAbstract.hs:512`).
            Term::Var(..) => {
                let es = t.spine(u);
                match es.first() {
                    Some(&crate::syntax_internal::Elim::Proj(_, p))
                        if crate::generalize::get_generalized_field_name(&t.qname(p).name.concrete.to_string())
                            .is_some() =>
                    {
                        elims(&es[1..], &mut work)?
                    }
                    _ => elims(es, &mut work)?,
                }
            }
            Term::MetaV(..) | Term::Dummy(..) => elims(t.spine(u), &mut work)?,
            Term::Def(q, _) => {
                match ext_lam_clauses(st, q) {
                    // An extended lambda prints as its clauses (`reifyExtLam`,
                    // `InternalToAbstract.hs:957`), not as its generated
                    // name: what they mention is what is printed.
                    Some(cls) => {
                        names.borrow_mut().push(q);
                        for cl in cls {
                            if crate::iapply_confluence::has_def_p(&cl.named_pats) {
                                continue;
                            }
                            pattern_names(t, &cl.named_pats, true, &name_ok)?;
                            work.extend(cl.body);
                        }
                    }
                    // An absurd lambda prints as `λ ()` (`reifyDef`'s
                    // `isAbsurdLambdaName x`, `InternalToAbstract.hs:786`).
                    None if t.qname(q).name.concrete.to_string().starts_with(".absurdlambda") => {
                        names.borrow_mut().push(q)
                    }
                    None => name_ok(q)?,
                }
                elims(t.spine(u), &mut work)?;
            }
            Term::Con(c, ci, _) => {
                // `record where` prints as a layout block upstream.
                if ci == agda_syntax::common::ConOrigin::ConORecWhere {
                    return Err("a record where expression");
                }
                name_ok(t.con_head(c).name)?;
                elims(t.spine(u), &mut work)?;
            }
            Term::Lam(_, b) => work.push(b.body),
            Term::Pi(d, b) => {
                work.push(t.dom(d).value);
                work.push(b.body.term);
            }
            Term::DontCare(x) => work.push(x),
            Term::Lit(_) | Term::Level(_) | Term::Sort(_) => {}
        }
    }
    Ok(())
}

/// The clauses of `q` if it is an extended lambda that `reifyDef` prints
/// as one (`funExtLam = Just _`, no system, no display form).
fn ext_lam_clauses(st: &TCState, q: crate::syntax_internal::QNameId) -> Option<&[crate::syntax_internal::Clause]> {
    let d = st.def_id(q).and_then(|d| st.definition(d))?;
    if !d.display.is_empty() {
        return None;
    }
    match &d.the_def {
        crate::monad::state::Defn::Function(f) => match f.ext_lam {
            Some((_, kind)) if kind != crate::monad::state::EXT_LAM_SYSTEM && f.with.is_none() => {
                Some(&f.clauses)
            }
            _ => None,
        },
        _ => None,
    }
}

/// The constructor and projection names in a clause's patterns, for
/// [`printable_`].
fn pattern_names(
    t: &crate::syntax_internal::Terms,
    ps: &[agda_syntax::common::NamedArg<crate::syntax_internal::DeBruijnPattern>],
    visible: bool,
    name_ok: &dyn Fn(crate::syntax_internal::QNameId) -> R<()>,
) -> R<()> {
    use crate::syntax_internal::Pattern;
    for p in ps {
        let shown = visible && p.info.hiding == Hiding::NotHidden;
        match &p.thing.thing {
            Pattern::ConP(c, _, qs) => {
                name_ok(t.con_head(c.clone()).name)?;
                pattern_names(t, qs, shown, name_ok)?;
            }
            Pattern::ProjP(_, q) => name_ok(q.clone())?,
            Pattern::DefP(_, q, qs) => {
                name_ok(q.clone())?;
                pattern_names(t, qs, shown, name_ok)?;
            }
            // A dot pattern prints by its origin (`reifyPatterns`,
            // `InternalToAbstract.hs:1354`), which this port's elaborator
            // does not always give as upstream's does: `test/Fail/Issue2047`'s
            // `λ { (valSuc _) → … }` came out `(valSuc .(suc-0 _))`.  One
            // under a hidden argument is stripped (`stripImps`), and is not
            // looked at.
            Pattern::DotP(..) if shown => return Err("a dot pattern in an extended lambda"),
            Pattern::DotP(..) => {}
            Pattern::VarP(..) | Pattern::LitP(..) | Pattern::IApplyP(..) => {}
        }
    }
    Ok(())
}

/// Does `v` mention a context variable named `_`?  This port's elaborator
/// leaves some variables unnamed where upstream's context names them (an
/// unnamed pattern variable printed `_` where agda says `x`).
fn unnamed_var(st: &TCState, env: &SiteEnv, v: TermId) -> R<()> {
    let t = &st.terms;
    let mut seen: rustc_hash::FxHashSet<(u32, u32)> = rustc_hash::FxHashSet::default();
    let mut work: Vec<(TermId, u32)> = vec![(v, 0)];
    while let Some((u, k)) = work.pop() {
        if !seen.insert((u.raw(), k)) {
            continue;
        }
        let push_elims = |es: &[crate::syntax_internal::Elim], work: &mut Vec<(TermId, u32)>| {
            for e in es {
                match *e {
                    crate::syntax_internal::Elim::Apply(_, a) => work.push((a, k)),
                    crate::syntax_internal::Elim::Proj(..) => {}
                    crate::syntax_internal::Elim::IApply(x, y, r) => work.extend([(x, k), (y, k), (r, k)]),
                }
            }
        };
        match t.term(u) {
            Term::Var(n, _) => {
                // A generalised variable prints as its field's name, not the
                // context variable's (see [`printable_`]).
                let gen_field = matches!(
                    t.spine(u).first(),
                    Some(&crate::syntax_internal::Elim::Proj(_, p))
                        if crate::generalize::get_generalized_field_name(&t.qname(p).name.concrete.to_string()).is_some()
                );
                if n >= k && !gen_field {
                    let i = (n - k) as usize;
                    let x = env.ctx.len().checked_sub(1 + i).and_then(|j| env.ctx.get(j));
                    match x {
                        Some(x) if !matches!(x.concrete, agda_syntax::concrete::name::Name::NoName { .. })
                            && x.concrete.to_raw_name() != "_" => {}
                        _ => return Err("a context variable named _"),
                    }
                }
                push_elims(t.spine(u), &mut work);
            }
            Term::Def(..) | Term::Con(..) | Term::MetaV(..) | Term::Dummy(..) => push_elims(t.spine(u), &mut work),
            Term::Lam(_, b) => work.push((b.body, k + 1)),
            Term::Pi(d, b) => {
                work.push((t.dom(d).value, k));
                work.push((b.body.term, k + 1));
            }
            Term::DontCare(x) => work.push((x, k)),
            Term::Lit(_) | Term::Level(_) | Term::Sort(_) => {}
        }
    }
    Ok(())
}

/// Does `v` contain a `primTransp` at a family that is a data type?
///
/// Upstream reduces `transp (λ i → D δ) φ a0` to the data type's generated
/// `trD` (`compData (Just trD) …`, `Primitive/Cubical.hs:574`), which stays
/// stuck on a base that is not a constructor and prints as
/// `Agda.Builtin.List.transpList (λ i → …) i0 xs`.  This port does not
/// generate `trD` and leaves the `transp` itself stuck there
/// (`primitive::cubical::kan::data_transp`), a neutral under a different
/// head: refused.  With no parameters or indices upstream's `compData` does
/// not go to `trD` (`Test/Fail/Issue6415` prints `primTransp (λ i₁ → S¹)`).
/// The family is looked at in weak-head normal form under its binder; one
/// that is not a lambda or a variable is refused too.
fn stuck_data_transp(st: &mut TCState, v: TermId) -> R<()> {
    let Some(transp) = crate::monad::builtin::get_primitive_name(st, agda_syntax::builtin::PrimitiveId::PrimTrans)
    else {
        return Ok(());
    };
    let mut fams: Vec<TermId> = Vec::new();
    {
        let t = &st.terms;
        let mut seen: rustc_hash::FxHashSet<u32> = rustc_hash::FxHashSet::default();
        let mut work: Vec<TermId> = vec![v];
        while let Some(u) = work.pop() {
            if !seen.insert(u.raw()) {
                continue;
            }
            let push_elims = |es: &[crate::syntax_internal::Elim], work: &mut Vec<TermId>| {
                for e in es {
                    match *e {
                        crate::syntax_internal::Elim::Apply(_, a) => work.push(a),
                        crate::syntax_internal::Elim::Proj(..) => {}
                        crate::syntax_internal::Elim::IApply(x, y, r) => work.extend([x, y, r]),
                    }
                }
            };
            match t.term(u) {
                Term::Def(q, _) => {
                    let es = t.spine(u);
                    if q == transp {
                        match es.get(1) {
                            Some(crate::syntax_internal::Elim::Apply(_, a)) => fams.push(*a),
                            _ => {}
                        }
                    }
                    push_elims(es, &mut work);
                }
                Term::Var(..) | Term::Con(..) | Term::MetaV(..) | Term::Dummy(..) => push_elims(t.spine(u), &mut work),
                Term::Lam(_, b) => work.push(b.body),
                Term::Pi(d, b) => {
                    work.push(t.dom(d).value);
                    work.push(b.body.term);
                }
                Term::DontCare(x) => work.push(x),
                Term::Lit(_) | Term::Level(_) | Term::Sort(_) => {}
            }
        }
    }
    for fam in fams {
        let body = match st.terms.term(fam) {
            Term::Lam(_, b) => b.body,
            Term::Var(..) => continue,
            _ => return Err("a transport whose family is not a lambda"),
        };
        let mut tc = Tc::new(st);
        let w = ni(crate::reduce::reduce(&mut tc, body), "the weak-head normal form of a transport's family")?;
        if let Term::Def(d, _) = tc.st.terms.term(w) {
            let is_data = tc
                .st
                .def_id(d)
                .and_then(|i| tc.st.definition(i))
                .is_some_and(|def| matches!(&def.the_def, crate::monad::state::Defn::Datatype(dd) if dd.n_pars + dd.n_ixs > 0));
            if is_data {
                return Err("a transport at a data type, which upstream prints as the data type's transpX");
            }
        }
    }
    Ok(())
}

/// `prettyTCMCtx TopCtx v` at `env`: `reify`, `abstractToConcrete`,
/// `pretty`.
fn pretty_term(st: &mut TCState, env: &SiteEnv, opts: PrintOptions, ps: &mut PrintState, v: TermId) -> R<Doc> {
    Ok(concrete_term(st, env, opts, ps, v)?.pretty())
}

/// [`pretty_term`] before the last step: the concrete expression.
fn concrete_term(
    st: &mut TCState,
    env: &SiteEnv,
    opts: PrintOptions,
    ps: &mut PrintState,
    v: TermId,
) -> R<agda_syntax::concrete::Expr> {
    printable(st, &env.site, v)?;
    stuck_data_transp(st, v)?;
    unnamed_var(st, env, v)?;
    let e = reify_at(st, env, opts, ps, v)?;
    a2c_expr_with(st, env, opts, ps, &e, true)
}

/// ragda's `--rich-messages` (`docs/rich-messages.md`): the two sides of a
/// conversion error, `lhs` (the one the checker had: agda's `compareTerm`
/// and `leqType` take the inferred side first) and `rhs` (the one it
/// wanted), with their first differing subterms marked
/// ([`agda_syntax::concrete::mismatch`]), and the lines that follow agda's
/// message: the two aligned, and where they differ.
fn rich_mismatch(lhs: &agda_syntax::concrete::Expr, rhs: &agda_syntax::concrete::Expr) -> Option<(Doc, Doc, Doc)> {
    use agda_syntax::concrete::mismatch::{first_mismatch, mark};
    let m = first_mismatch(lhs, rhs)?;
    let (a, b) = (mark(lhs, &m.path_a).pretty(), mark(rhs, &m.path_b).pretty());
    let mut lines = vec![
        agda_syntax::common::pretty::rich_section("Expected", text("Expected:"))
        .beside_sp(b.clone()),
        agda_syntax::common::pretty::rich_section("Actual", text("Actual:"))
        .beside(text("  "))
        .beside_sp(a.clone()),
    ];
    if !m.steps.is_empty() {
        let phrases: Vec<String> = m.steps.iter().map(|s| s.phrase()).collect();
        lines.push(text(format!("They differ in {}.", phrases.join(", in "))));
    }
    Some((a, b, vcat(lines)))
}

fn reify_at(st: &mut TCState, env: &SiteEnv, opts: PrintOptions, ps: &mut PrintState, v: TermId) -> R<a::Expr> {
    // `isInteractionMeta`: a hole prints as `?n`, in an error as anywhere.
    let interaction_of = crate::interaction::goals::interaction_metas(st);
    let mut tc = Tc::new(st);
    let module = env.site.module;
    let display_origins = tc
        .st.printing.display_origins.clone();
    let supply = std::mem::replace(
        &mut ps.supply,
        agda_syntax::abstract_syntax::name::NameIdSupply::new(
            agda_syntax::top_level_module_name::ModuleNameHash(u64::MAX - 1),
        ),
    );
    let mut r = Reifier {
        tc: &mut tc,
        ctx: env.ctx.clone(),
        opts,
        supply,
        scope: env.scope.clone(),
        interaction_of,
        module_free_vars: Box::new(move |tc: &mut Tc<'_>, x| {
            let mname = tc.st.terms.qname(x).module_name.clone();
            let mid = tc.st.side.intern_module(mname);
            tc.scoped(
                |e| Rc::make_mut(&mut e.cold).current_module = module,
                |tc| crate::rules::decl::get_module_free_vars(tc, mid),
            )
        }),
        base_ctx_len: env.ctx.len() - env.unchecked as usize,
        base_checkpoint: env.site.checkpoint,
        display_origins,
        let_folds: env.let_folds.clone(),
        metas_bare: false,
        register_bare_metas: false,
        printing_pattern_lambdas: Vec::new(),
        domain_free_pi: false,
        underscore_binders: 0,
    };
    let e = r.reify_term(true, v, 0);
    let underscore_binders = r.underscore_binders;
    ps.supply = std::mem::replace(
        &mut r.supply,
        agda_syntax::abstract_syntax::name::NameIdSupply::new(
            agda_syntax::top_level_module_name::ModuleNameHash::NONE,
        ),
    );
    let e = ni(e, "reify")?;
    // A printed binder named `_` (`Abs "_"`): this port's checker names some
    // binders `_` where upstream's has a name (`test/Fail/Issue8700c`: an
    // `hcomp`'s `λ i → isOneEmpty` from a reduction, `λ _ → isOneEmpty` here).
    // One that is not printed (inside a hidden argument, `reifyWhen False`)
    // is harmless: `transport`'s level family `λ _ → ℓ` in the cubical
    // library.
    if underscore_binders > 0 {
        return Err("a binder named _");
    }
    Ok(e)
}

/// `prettyTCM v` with no `prettyTCMCtx`: `abstractToConcrete_` starts from
/// the precedence of the scope the message is printed in
/// (`makeEnv`'s `currentScope`, `AbstractToConcrete.hs:264`), not
/// `TopCtx`.  An error raised while checking an argument is printed in the
/// argument's scope, whose precedence is `ArgumentCtx`, so an application
/// there is bracketed: `are not equal at type (D A)` (test/Fail/Issue821).
fn pretty_term_scope_prec(
    st: &mut TCState,
    env: &SiteEnv,
    opts: PrintOptions,
    ps: &mut PrintState,
    v: TermId,
) -> R<Doc> {
    printable(st, &env.site, v)?;
    unnamed_var(st, env, v)?;
    let e = reify_at(st, env, opts, ps, v)?;
    a2c_with(st, env, opts, ps, &e, false)
}

fn a2c_at(st: &TCState, env: &SiteEnv, opts: PrintOptions, ps: &mut PrintState, e: &a::Expr) -> R<Doc> {
    a2c_with(st, env, opts, ps, e, true)
}

/// `withContextPrecedence (ArgumentCtx PreferParen) $ pretty =<<
/// abstractToConcreteHiding a a` (`Pretty/Call.hs:237`, `hPretty`): an
/// argument with its hiding and name, at argument precedence.
fn named_arg_doc(
    st: &TCState,
    env: &SiteEnv,
    opts: PrintOptions,
    ps: &mut PrintState,
    arg: &agda_syntax::common::NamedArg<a::Expr>,
) -> R<Doc> {
    let mut a2c = AbsToCon::make_env(
        env.scope.clone(),
        env.taken.clone(),
        a2c_builtins_of(st),
        opts.unicode,
        &mut ps.concrete_names,
    );
    a2c.def_site_files = crate::interaction::abs_to_con::message_def_site_files();
    if opts.print_pattern_synonyms {
        a2c.set_pattern_syns(&st.pattern_syns);
    }
    a2c.hidden_argument_puns = opts.hidden_argument_puns;
    a2c.refuse_metas = !metas_numbered(st);
    a2c.meta_base = crate::interaction::goals::meta_number_base(st);
    let c = ni(a2c.named_arg_in_argument_ctx(arg), "abstractToConcrete of an argument")?;
    Ok(c.pretty())
}

fn a2c_with(st: &TCState, env: &SiteEnv, opts: PrintOptions, ps: &mut PrintState, e: &a::Expr, top: bool) -> R<Doc> {
    Ok(a2c_expr_with(st, env, opts, ps, e, top)?.pretty())
}

/// [`a2c_with`] before printing.
fn a2c_expr_with(
    st: &TCState,
    env: &SiteEnv,
    opts: PrintOptions,
    ps: &mut PrintState,
    e: &a::Expr,
    top: bool,
) -> R<agda_syntax::concrete::Expr> {
    let mut a2c = AbsToCon::make_env(
        env.scope.clone(),
        env.taken.clone(),
        a2c_builtins_of(st),
        opts.unicode,
        &mut ps.concrete_names,
    );
    a2c.def_site_files = crate::interaction::abs_to_con::message_def_site_files();
    if opts.print_pattern_synonyms {
        a2c.set_pattern_syns(&st.pattern_syns);
    }
    a2c.hidden_argument_puns = opts.hidden_argument_puns;
    a2c.refuse_metas = !metas_numbered(st);
    a2c.meta_base = crate::interaction::goals::meta_number_base(st);
    let c = if top { ni(a2c.expr_top(e), "abstractToConcrete")? } else { ni(a2c.expr(e), "abstractToConcrete")? };
    Ok(c)
}

/* -------------------------------------------------------------------------- */
/* PrettyTCM ConversionError (Conversion/Errors.hs:681-718)                    */
/* -------------------------------------------------------------------------- */

/// `WhyUnequalTypes`, the ported half.
enum WhyUnequal {
    /// `UnequalDomain a b`, already verbalised.
    Domain(&'static str, &'static str),
    /// `UnequalHiding a b`, verbalised with `Indefinite`.
    Hiding(&'static str, &'static str),
}

/// `HeadMismatch`, as far as it changes what is printed when the two terms
/// print differently: only `HdmTypes` does.
enum Hdm {
    None,
    Types(WhyUnequal),
    /// Any other mismatch: it only adds an explanation when the two terms
    /// print the same, which is refused.
    Other,
}

fn relevance_word(r: &agda_syntax::common::Relevance) -> &'static str {
    use agda_syntax::common::Relevance as Rel;
    match r {
        Rel::Relevant(_) => "relevant",
        Rel::Irrelevant(_) => "irrelevant",
        Rel::ShapeIrrelevant(_) => "shape-irrelevant",
    }
}

fn quantity_word(q: &agda_syntax::common::Quantity) -> &'static str {
    use agda_syntax::common::Quantity as Q;
    match q {
        Q::Quantity0(_) => "erased",
        Q::Quantity1(_) => "linear",
        Q::Quantityω(_) => "unrestricted",
    }
}

/// `verbalize (Indefinite h)` (`Errors.hs:2256,2301`).
fn hiding_indefinite(h: &Hiding) -> &'static str {
    match h {
        Hiding::Hidden => "a hidden",
        Hiding::NotHidden => "a visible",
        Hiding::Instance(_) => "an instance",
    }
}

/// `headMismatch` (`Conversion/Errors.hs:405-437`).
fn head_mismatch(st: &TCState, l: TermId, r: TermId) -> R<Hdm> {
    let t = &st.terms;
    Ok(match (t.term(l), t.term(r)) {
        (Term::Var(..), Term::Def(..))
        | (Term::Def(..), Term::Var(..))
        | (Term::Var(..), Term::Con(..))
        | (Term::Con(..), Term::Var(..))
        | (Term::Var(..), Term::Var(..)) => Hdm::Other,
        (Term::Pi(d1, _), Term::Pi(d2, _)) => {
            let i1 = t.arg_info(t.dom(d1).info);
            let i2 = t.arg_info(t.dom(d2).info);
            let (m1, m2) = (&i1.modality, &i2.modality);
            if !agda_syntax::common::same_relevance(&m1.relevance, &m2.relevance) {
                Hdm::Types(WhyUnequal::Domain(relevance_word(&m1.relevance), relevance_word(&m2.relevance)))
            } else if !agda_syntax::common::same_quantity(&m1.quantity, &m2.quantity) {
                Hdm::Types(WhyUnequal::Domain(quantity_word(&m1.quantity), quantity_word(&m2.quantity)))
            } else if !agda_syntax::common::same_polarity(m1.polarity, m2.polarity)
                || !agda_syntax::common::same_cohesion(m1.cohesion, m2.cohesion)
            {
                return Err("a polarity or cohesion mismatch");
            } else if !agda_syntax::common::same_hiding(&i1.hiding, &i2.hiding) {
                Hdm::Types(WhyUnequal::Hiding(hiding_indefinite(&i1.hiding), hiding_indefinite(&i2.hiding)))
            } else {
                Hdm::None
            }
        }
        (Term::Def(..), Term::Def(..)) => Hdm::Other,
        _ => Hdm::None,
    })
}

#[allow(clippy::too_many_arguments)]
fn conversion_error(
    st: &mut TCState,
    recs: &ErrorRecords,
    d: &TypeErrorData,
    opts: PrintOptions,
    ps: &mut PrintState,
    cmp: Comparison,
    lhs: TermId,
    rhs: TermId,
    ty: Option<Type>,
    zip: &ConvZip,
) -> R<Doc> {
    // `flattenConversionError`'s `seek`: only a zipper that `seek` walks to
    // `ConvStop` without reifying a frame is printed (`Here`).  The binders
    // `seek` moves into the context (`addContext (name, dom)` for a
    // `ConvLam`/`ConvCod`) are the error's innermost context entries; see
    // `ConvZip::seek_binders`.
    let binders = match zip {
        ConvZip::Floating(fs) => {
            if !ConvZip::seeks_to_stop(fs) {
                return Err("a conversion zipper with a frame that is reified");
            }
            ConvZip::seek_binders(fs)
        }
        ConvZip::Finished { here, binders } => {
            if !here {
                return Err("a conversion zipper with a frame that is reified");
            }
            *binders
        }
    };
    let es = error_site(st, recs, d)?;
    let env = site_env(st, recs.top_module, &es.site, binders, ps)?;
    // `headMismatch` reads the terms as they were compared.
    let hdm = head_mismatch(st, lhs, rhs)?;
    let frozen = |i: usize| es.inst.get(i).copied().flatten().map(|(t, _)| t).ok_or("a term that did not instantiate");
    // `prettyInEqual Here hdm lhs rhs`.
    let e1 = concrete_term(st, &env, opts, ps, frozen(0)?)?;
    let e2 = concrete_term(st, &env, opts, ps, frozen(1)?)?;
    // ragda's `--rich-messages`: the differing subterms marked, and lines
    // after agda's own (`docs/rich-messages.md`).
    let (d1, d2, rich) = match agda_syntax::common::pretty::rich_messages().then(|| rich_mismatch(&e1, &e2)).flatten() {
        Some((d1, d2, rich)) => (d1, d2, Some(rich)),
        None => (e1.pretty(), e2.pretty(), None),
    };
    let (what, disamb) = match hdm {
        Hdm::Types(x) => {
            let ecore: Vec<Doc> = match x {
                WhyUnequal::Domain(a, b) => {
                    let mut v = pwords("one has");
                    // `hlKeyword (text (verbalize a))`.
                    v.push(agda_syntax::common::pretty::hl_keyword(text(a)));
                    v.extend(pwords("domain, while the other is"));
                    v.push(agda_syntax::common::pretty::hl_keyword(text(b)).beside(text(".")));
                    v
                }
                WhyUnequal::Hiding(a, b) => {
                    let mut v = pwords("one takes");
                    v.push(agda_syntax::common::pretty::hl_keyword(text(a)));
                    v.extend(pwords("argument, while the other takes"));
                    v.push(agda_syntax::common::pretty::hl_keyword(text(b)));
                    v.push(text("argument."));
                    v
                }
            };
            (true, Some(fsep(ecore)))
        }
        // `displayDisamb` (and the other mismatches): something is added only
        // when the two print the same, which needs the display-form-free
        // re-render this port does not have.
        Hdm::None | Hdm::Other => {
            if render(&d1) == render(&d2) {
                return Err("the two terms print the same");
            }
            (false, None)
        }
    };
    let because = disamb.is_some();
    let disambs = nest(2, disamb.unwrap_or_else(empty));
    let body = match ty {
        // `FailAsTermsOf t t`: `pureBlockOrEqualType t t` is `Right True`.
        Some(t) => {
            let _ = t;
            // `"are not equal at type " <> prettyTCM lhs_t`: not
            // `prettyTCMCtx TopCtx`, unlike the terms.
            let dt = pretty_term_scope_prec(st, &env, opts, ps, frozen(2)?)?;
            let mut line = text("are not equal at type ").beside(dt);
            if because {
                line = line.beside(text(",").beside_sp(text("because:")));
            }
            vcat([text("The terms"), nest(2, d1), text("and"), nest(2, d2), line, disambs])
        }
        None => match cmp {
            Comparison::CmpEq => {
                let head = if what { "function types" } else { "types" };
                let mut line = text("are not equal");
                if because {
                    line = line.beside(text(",").beside_sp(text("because:")));
                }
                vcat([
                    text("The").beside_sp(text(head)),
                    nest(2, d1),
                    text("and"),
                    nest(2, d2),
                    line,
                    disambs,
                ])
            }
            Comparison::CmpLeq => {
                let head = if what { "function type" } else { "type" };
                vcat([
                    text("The").beside_sp(text(head)),
                    nest(2, d1),
                    text("is not a subtype of"),
                    nest(2, d2),
                    if because { text("because:") } else { empty() },
                    disambs,
                ])
            }
        },
    };
    Ok(match rich {
        Some(r) => vcat([body, r]),
        None => body,
    })
}

/* -------------------------------------------------------------------------- */
/* PrettyTCM Call (Pretty/Call.hs)                                             */
/* -------------------------------------------------------------------------- */

/// `prettyTCM (clEnv e ^. eCall)`: the innermost interesting call, printed in
/// its own closure.
fn call_frame(
    st: &mut TCState,
    recs: &ErrorRecords,
    call: Option<&Rc<CallNode>>,
    frame_ty: Option<TermId>,
    frame_terms: Option<&(u32, Vec<Option<(TermId, bool)>>)>,
    conversion: bool,
    err_site: &PrintSite,
    opts: PrintOptions,
    ps: &mut PrintState,
) -> R<(Doc, Option<agda_syntax::position::Range>)> {
    // The terms of call `i`, as of the throw (`record_error_site`).
    let terms_of = |i: u32| -> R<Vec<TermId>> {
        match frame_terms {
            Some((j, ts)) if *j == i => ts
                .iter()
                .map(|t| t.map(|(t, _)| t).ok_or("a frame's term that did not instantiate"))
                .collect(),
            _ => Err("the frame's terms were not recorded at the error"),
        }
    };
    // `envRange` is the range of the innermost call that has one, interesting
    // or not (`traceClosureCall`).  `None` while undecided, `Some(None)`
    // once a call whose range is not known here has decided it.
    let mut range: Option<Option<agda_syntax::position::Range>> = None;
    let mut decide = |r: Option<agda_syntax::position::Range>| {
        if range.is_none() {
            range = Some(r);
        }
    };
    let mut cur = call.cloned();
    while let Some(n) = cur {
        match n.call {
            // `interestingCall` is `False` for these: they never become
            // `envCall`.  `InferDef x` has `x`'s range.
            // A range-only frame (`Tc::trace_range`) is invisible here: it exists
            // for meta ranges, and the error range is derived as it always was.
            Call::Range => {}
            Call::InferVar | Call::InferDef(_) | Call::SetRange => decide(None),
            Call::Recorded(i) => match recs.calls.get(i as usize) {
                Some(CallRecord::Uninteresting) => {}
                Some(CallRecord::RangeOnly(_)) => decide(None),
                Some(CallRecord::SetRange(r)) => decide(Some(r.clone())),
                Some(CallRecord::CheckExpr { expr, range: r, site, .. }) => {
                    // The type as of the throw (`record_error_site`).
                    let ty = frame_ty.ok_or("the frame's type did not instantiate")?;
                    let expr = expr.as_deref().ok_or("the frame's expression was not kept")?;
                    let d = check_expr_frame(st, recs, expr, ty, site, opts, ps)?;
                    let r = r.clone();
                    // A call with no range does not set `envRange`; the walk
                    // would go on outwards, which this does not.
                    decide((!matches!(r, agda_syntax::position::Range::None)).then_some(r));
                    // Under a pragma the expression's range is not the one
                    // upstream gives it (see [`CHECK_PRAGMA`]).
                    let mut up = n.parent.clone();
                    while let Some(p) = up {
                        if let Call::Recorded(j) = p.call {
                            if matches!(recs.calls.get(j as usize), Some(CallRecord::Opaque(w)) if *w == CHECK_PRAGMA) {
                                return Ok((d, None));
                            }
                        }
                        up = p.parent.clone();
                    }
                    return Ok((d, range.flatten()));
                }
                Some(CallRecord::FunDef { f, range: r, site }) => {
                    decide(r.clone());
                    let env = site_env(st, recs.top_module, site, 0, ps)?;
                    let mut ws = pwords("when checking the definition of");
                    ws.push(qname_doc(st, &env, opts, ps, *f)?);
                    return Ok((fsep(ws), range.flatten()));
                }
                Some(CallRecord::IApplyConfluence { f, fn_, l, r, r_simp, site, err }) => {
                    decide(None);
                    let env = site_env(st, recs.top_module, site, 0, ps)?;
                    let frozen = |t: &Option<(TermId, bool)>| -> R<TermId> {
                        match t {
                            Some((t, false)) => Ok(*t),
                            Some((_, true)) => Err("a metavariable in a boundary check's terms"),
                            None => Err("a boundary check's term that did not simplify"),
                        }
                    };
                    let dl = pretty_term(st, &env, opts, ps, frozen(l)?)?;
                    let dr_simp = pretty_term(st, &env, opts, ps, frozen(r_simp)?)?;
                    if conversion {
                        // `maybeDropCall`: `u_p == u' && v_p == v'`.
                        let (ea, eb) = err.as_ref().ok_or("a boundary check's error raised in another context")?;
                        let da = pretty_term(st, &env, opts, ps, frozen(ea)?)?;
                        let db = pretty_term(st, &env, opts, ps, frozen(eb)?)?;
                        if render(&dl) == render(&da) && render(&dr_simp) == render(&db) {
                            // `localTC (set eCall oldCall) $ typeError e'`.
                            cur = n.parent.clone();
                            continue;
                        }
                    }
                    let dr = pretty_term(st, &env, opts, ps, frozen(r)?)?;
                    let dfn = pretty_term(st, &env, opts, ps, frozen(fn_)?)?;
                    let mut head = pwords("when checking that a clause of");
                    head.push(qname_doc(st, &env, opts, ps, *f)?);
                    head.extend(pwords("has the correct boundary."));
                    let mut tail = pwords("must be equal, since");
                    tail.push(dfn);
                    tail.extend(pwords("could reduce to either."));
                    let d = vcat([
                        fsep(head),
                        text(""),
                        text("Specifically, the terms"),
                        nest(2, dl),
                        text("and"),
                        nest(2, dr),
                        fsep(tail),
                    ]);
                    return Ok((d, range.flatten()));
                }
                Some(CallRecord::MetaSolution { m, range: r, site, .. }) => {
                    decide(r.clone());
                    let ts = terms_of(i)?;
                    let env = site_env(st, recs.top_module, site, 0, ps)?;
                    let dv = pretty_term(st, &env, opts, ps, ts[1])?;
                    let dm = meta_id_doc(st, *m)?;
                    let da = pretty_term(st, &env, opts, ps, ts[0])?;
                    let mut ws = pwords("when checking that the solution");
                    ws.push(dv);
                    ws.extend(pwords("of metavariable"));
                    ws.push(dm);
                    ws.extend(pwords("has the expected type"));
                    ws.push(da);
                    return Ok((fsep(ws), range.flatten()));
                }
                Some(CallRecord::TargetType { range: r, site, .. }) => {
                    decide(r.clone());
                    let ts = terms_of(i)?;
                    let env = site_env(st, recs.top_module, site, 0, ps)?;
                    let di = pretty_term(st, &env, opts, ps, ts[0])?;
                    let de = pretty_term(st, &env, opts, ps, ts[1])?;
                    let d = sep([
                        text("when checking that the inferred type of an application"),
                        nest(2, di),
                        text("matches the expected type"),
                        nest(2, de),
                    ]);
                    return Ok((d, range.flatten()));
                }
                Some(CallRecord::WithFunctionType { range: r, site, .. }) => {
                    decide(r.clone());
                    let ts = terms_of(i)?;
                    let env = site_env(st, recs.top_module, site, 0, ps)?;
                    let da = pretty_term(st, &env, opts, ps, ts[0])?;
                    let mut ws = pwords("when checking that the type");
                    ws.push(da);
                    ws.extend(pwords("of the generated with function is well-formed"));
                    // `parens $ url $ docsUrl "language/with-abstraction.html#…"`.
                    ws.push(agda_syntax::common::pretty::parens(agda_syntax::common::pretty::url(
                        "https://agda.readthedocs.io/en/v2.9.0/language/with-abstraction.html#ill-typed-with-abstractions",
                    )));
                    return Ok((fsep(ws), range.flatten()));
                }
                Some(CallRecord::DotPattern { expr, range: r, site, .. }) => {
                    decide(r.clone());
                    let ts = terms_of(i)?;
                    let env = site_env(st, recs.top_module, site, 0, ps)?;
                    no_inserted_lambda(expr)?;
                    let de = a2c_at(st, &env, opts, ps, expr)?;
                    let dv = pretty_term(st, &env, opts, ps, ts[0])?;
                    let mut ws = pwords("when checking that the given dot pattern");
                    ws.push(de);
                    ws.extend(pwords("matches the inferred value"));
                    ws.push(dv);
                    return Ok((fsep(ws), range.flatten()));
                }
                // ```haskell
                // CheckPattern p tel t -> addContext tel $ fsep $
                //   pwords "when checking that the pattern" ++ [prettyA p] ++
                //   pwords "has type" ++ [prettyTCM t]
                // ```
                // (`Pretty/Call.hs:63`).
                Some(CallRecord::CheckPattern { pat, binders, range: r, site, .. }) => {
                    decide(r.clone());
                    let ts = terms_of(i)?;
                    let env = tel_env(st, recs.top_module, site, *binders, ps)?;
                    let dp = a2c_pattern(st, &env, opts, ps, pat)?;
                    let dt = pretty_lhs_term(st, &env, opts, ps, ts[0])?;
                    let mut ws = pwords("when checking that the pattern");
                    ws.push(dp);
                    ws.extend(pwords("has type"));
                    ws.push(dt);
                    return Ok((fsep(ws), range.flatten()));
                }
                Some(CallRecord::PatternLinearity { value, name, range: r }) => {
                    decide(r.clone());
                    let mut ws = pwords("when checking that all occurrences of pattern variable");
                    ws.push(text(name.clone()));
                    ws.extend(pwords(if *value { "have the same value" } else { "have the same type" }));
                    return Ok((fsep(ws), range.flatten()));
                }
                Some(CallRecord::Lhs { call, range: r }) => {
                    decide(r.clone());
                    let d = lhs_frame_doc(st, recs.top_module, &call.site, &call.clause.lhs, opts, ps)?;
                    return Ok((d, range.flatten()));
                }
                // ```haskell
                // CheckArguments r es t0 t1 -> do
                //   TelV tel cod <- telView t0
                //   let prefix = pwords "when checking that" ++ map hPretty es ++
                //         pwords (P.singPlural es "is a valid argument" "are valid arguments")
                //   case unEl cod of
                //     Dummy{} -> fsep $ prefix ++
                //       pwords "to a function accepting arguments of type" ++ [prettyTCM tel]
                //     _ -> fsep $ prefix ++ pwords "to a function of type" ++ [prettyTCM t0]
                // ```
                //
                // (`Pretty/Call.hs:97`), `hPretty a = withContextPrecedence
                // (ArgumentCtx PreferParen) $ pretty =<< abstractToConcreteHiding a a`.
                // The `Dummy` codomain is refused.
                Some(CallRecord::CheckArgs { args, range: r, site, .. }) => {
                    decide((!matches!(r, agda_syntax::position::Range::None)).then(|| r.clone()));
                    let ts = terms_of(i)?;
                    let mut cod = ts[0];
                    loop {
                        match st.terms.term(cod) {
                            crate::syntax_internal::Term::Pi(_, b) => cod = b.body.term,
                            crate::syntax_internal::Term::Dummy(..) => {
                                return Err("a CheckArguments frame whose type ends in a dummy")
                            }
                            _ => break,
                        }
                    }
                    let env = site_env(st, recs.top_module, site, 0, ps)?;
                    let mut ws = pwords("when checking that");
                    for a in args {
                        no_inserted_lambda(&a.thing.thing)?;
                        ws.push(named_arg_doc(st, &env, opts, ps, a)?);
                    }
                    ws.extend(pwords(if args.len() == 1 { "is a valid argument" } else { "are valid arguments" }));
                    ws.extend(pwords("to a function of type"));
                    ws.push(pretty_term(st, &env, opts, ps, ts[0])?);
                    return Ok((fsep(ws), range.flatten()));
                }
                Some(CallRecord::InferExpr { expr, range: r, site }) => {
                    let expr = expr.as_deref().ok_or("the frame's expression was not kept")?;
                    let env = site_env(st, recs.top_module, site, 0, ps)?;
                    no_inserted_lambda(expr)?;
                    let de = a2c_at(st, &env, opts, ps, expr)?;
                    decide((!matches!(r, agda_syntax::position::Range::None)).then(|| r.clone()));
                    let mut ws = pwords("when inferring the type of");
                    ws.push(de);
                    return Ok((fsep(ws), range.flatten()));
                }
                Some(CallRecord::Opaque(w)) => {
                    if std::env::var_os("RAGDA_ERROR_DEBUG").is_some() {
                        eprintln!("error_pretty: innermost call {w}");
                    }
                    return Err("the innermost call is not rendered");
                }
                None => return Err("the innermost call is not rendered"),
            },
            // ```haskell
            // CheckDataDef _ x ps cs -> fsep $ pwords "when checking the definition of" ++ [prettyTCM x]
            // CheckRecDef _ x ps cs  -> fsep $ pwords "when checking the definition of" ++ [prettyTCM x]
            // ```
            //
            // (`Pretty/Call.hs`), `x` printed in the call's closure: its
            // scope is the error site's (neither call enters a scope, and an
            // error under one is raised before any other interesting call
            // only from the declaration itself), and the name is global.
            Call::CheckDataDef(x) | Call::CheckRecDef(x) => {
                decide(known_range(&n.range));
                let env = site_env(st, recs.top_module, err_site, 0, ps)?;
                let mut ws = pwords("when checking the definition of");
                ws.push(qname_doc(st, &env, opts, ps, x)?);
                return Ok((fsep(ws), range.flatten()));
            }
            _ => return Err("the innermost call is not rendered"),
        }
        cur = n.parent.clone();
    }
    Err("no call recorded")
}

/// `prettyTCM m` for a `MetaId` (`Pretty.hs:420`): `prettyTCM (NamedMeta
/// mn m)` with its name suggestion, `_` ++ `mn` ++ `_n`.  A meta of another
/// module would be qualified by it; only the loaded module's are printed,
/// and only while its numbering is upstream's.
fn meta_id_doc(st: &TCState, m: agda_syntax::common::MetaId) -> R<Doc> {
    if !crate::interaction::goals::meta_number_printable(st, m) {
        return Err("a metavariable whose number is not known to be upstream's");
    }
    let base = crate::interaction::goals::meta_number_base(st);
    Ok(text(crate::interaction::abs_to_con::named_meta(st.meta_suggestion(m), m.id.saturating_sub(base))))
}

/// `prettyTCM q` for a defined name (`Pretty.hs:330`): `definedAt
/// (nameBindingSite q) . hlNameKind nk . pretty <$> abstractToConcrete_ q`,
/// the last `lookupQName AmbiguousConProjs` (`AbstractToConcrete.hs:758`),
/// at `env`.
fn qname_doc(
    st: &TCState,
    env: &SiteEnv,
    opts: PrintOptions,
    ps: &mut PrintState,
    q: crate::syntax_internal::QNameId,
) -> R<Doc> {
    let mut a2c = AbsToCon::make_env(
        env.scope.clone(),
        env.taken.clone(),
        a2c_builtins_of(st),
        opts.unicode,
        &mut ps.concrete_names,
    );
    a2c.def_site_files = crate::interaction::abs_to_con::message_def_site_files();
    let x = st.terms.qname(q).clone();
    let c = ni(
        a2c.lookup_qname(agda_syntax::scope::base::AllowAmbiguousNames::AmbiguousConProjs, &x),
        "abstractToConcrete of a definition's name",
    )?;
    Ok(crate::interaction::abs_to_con::pretty_tcm_qname_st(st, q, c.pretty()))
}

/// Does `e` contain a lambda the scope checker inserted (an operator section
/// `tt ∷_`)?  `abstractToConcrete` prints it back as a section, where
/// upstream's frame shows `λ section → tt ∷ section`; and the type checked
/// against names the binder.  Measured on `Fail/Issue7741`, so refused.
fn no_inserted_lambda(e: &a::Expr) -> R<()> {
    let mut work: Vec<&a::Expr> = vec![e];
    while let Some(e) = work.pop() {
        match e {
            a::Expr::ScopedExpr(s) => work.push(&s.expr),
            a::Expr::App(ap) => {
                work.push(&ap.fun);
                work.push(&ap.arg.thing.thing);
            }
            a::Expr::Lam(l) => {
                if let a::LamBinding::DomainFree(df) = &l.binding {
                    if df.binder.info.origin == agda_syntax::common::Origin::Inserted {
                        return Err("an inserted lambda (an operator section) in the frame");
                    }
                }
                work.push(&l.body);
            }
            _ => {}
        }
    }
    Ok(())
}

/// `CheckExprCall cmp e t -> fsep $ pwords "when checking that the
/// expression" ++ [prettyA e] ++ pwords "has type" ++ [prettyTCM t]`
/// (`Pretty/Call.hs:80`).
fn check_expr_frame(
    st: &mut TCState,
    recs: &ErrorRecords,
    e: &a::Expr,
    t: TermId,
    site: &PrintSite,
    opts: PrintOptions,
    ps: &mut PrintState,
) -> R<Doc> {
    let env = site_env(st, recs.top_module, site, 0, ps)?;
    no_inserted_lambda(e)?;
    let de = a2c_at(st, &env, opts, ps, e)?;
    let dt = pretty_term(st, &env, opts, ps, t)?;
    let mut ws = pwords("when checking that the expression");
    ws.push(de);
    ws.extend(pwords("has type"));
    ws.push(dt);
    Ok(fsep(ws))
}

/// `prettyTCM (CheckExprCall cmp e t)` (`Pretty/Call.hs:80`), for a warning
/// raised where that call is the innermost one, in the scope and context it
/// was traced in (`site`):
///
/// ```haskell
/// fsep $ pwords "when checking that the expression"
///     ++ [prettyA e] ++ pwords "has type" ++ [prettyTCM t]
/// ```
///
/// As [`clause_frame`]: nothing is printed inside a submodule, under a
/// non-default printing option or `--cubical`, or for an expression or type
/// the printers refuse.
pub fn expr_frame(
    st: &mut TCState,
    top_module: Option<ModuleId>,
    site: &PrintSite,
    e: &a::Expr,
    t: TermId,
    opts: PrintOptions,
) -> Result<String, &'static str> {
    printing_as_checked(st, opts)?;
    let mut ps = PrintState::default();
    let env = site_env(st, top_module, site, 0, &mut ps)?;
    no_inserted_lambda(e)?;
    let de = a2c_at(st, &env, opts, &mut ps, e)?;
    // `prettyTCM t` in the state the warning is raised in.
    let (t, metas) = freeze(&mut Tc::new(st), t).ok_or("the expression's type did not instantiate")?;
    if metas && !metas_numbered(st) {
        return Err("a metavariable in the expression's type");
    }
    let dt = pretty_term(st, &env, opts, &mut ps, t)?;
    one_spelling(&ps)?;
    let mut ws = pwords("when checking that the expression");
    ws.push(de);
    ws.extend(pwords("has type"));
    ws.push(dt);
    Ok(render_noted(&fsep(ws)))
}

/// `prettyTCM v` for each of `ts`, for a warning raised at `site`, whose
/// `binders` innermost context entries were added by the checker from a
/// telescope (`addContext gamma1`: they are printed with the fresh,
/// not-in-scope names upstream's `addContext` gives them, as for
/// [`ConvZip::seek_binders`]).  One variable, one spelling across the terms.
///
/// As [`expr_frame`]: nothing is printed inside a submodule, under a
/// non-default printing option or `--cubical`, or for a term the printers
/// refuse or one with a metavariable in it.
pub fn terms_at(
    st: &mut TCState,
    top_module: Option<ModuleId>,
    site: &PrintSite,
    binders: u32,
    ts: &[TermId],
    opts: PrintOptions,
) -> Result<Vec<String>, &'static str> {
    Ok(terms_at_docs(st, top_module, site, binders, ts, opts)?.iter().map(render).collect())
}

/// [`terms_at`], the documents.
pub fn terms_at_docs(
    st: &mut TCState,
    top_module: Option<ModuleId>,
    site: &PrintSite,
    binders: u32,
    ts: &[TermId],
    opts: PrintOptions,
) -> Result<Vec<Doc>, &'static str> {
    printing_as_checked(st, opts)?;
    let mut ps = PrintState::default();
    let env = site_env(st, top_module, site, binders, &mut ps)?;
    let mut out = Vec::with_capacity(ts.len());
    for &t in ts {
        let (t, metas) = freeze(&mut Tc::new(st), t).ok_or("a term that did not instantiate")?;
        if metas && !metas_numbered(st) {
            return Err("a metavariable in a term");
        }
        out.push(pretty_term(st, &env, opts, &mut ps, t)?);
    }
    one_spelling(&ps)?;
    Ok(out)
}

/// `prettyTCM (CheckPrimitive _ x e)` (`Pretty/Call.hs:159`), for a warning
/// raised where that call is the innermost one, in the scope and context it
/// was traced in (`site`):
///
/// ```haskell
/// CheckPrimitive _ x e -> fsep $
///   pwords "when checking that the type of the primitive function" ++
///   [prettyTCM x] ++ pwords "is" ++ [prettyA e]
/// ```
///
/// `x` is the name as the scope spells it.  As [`expr_frame`]: nothing is
/// printed inside a submodule, under a non-default printing option or
/// `--cubical`, or for an expression the printer refuses.
pub fn primitive_frame(
    st: &mut TCState,
    top_module: Option<ModuleId>,
    site: &PrintSite,
    x: &str,
    e: &a::Expr,
    opts: PrintOptions,
) -> Result<String, &'static str> {
    printing_as_checked(st, opts)?;
    let mut ps = PrintState::default();
    let env = site_env(st, top_module, site, 0, &mut ps)?;
    no_inserted_lambda(e)?;
    let de = a2c_at(st, &env, opts, &mut ps, e)?;
    one_spelling(&ps)?;
    let mut ws = pwords("when checking that the type of the primitive function");
    ws.push(text(x));
    ws.extend(pwords("is"));
    ws.push(de);
    Ok(render_noted(&fsep(ws)))
}

/// `prettyTCM (IsType_ e)` (`Pretty/Call.hs:76`), for a warning raised where
/// that call is the innermost one, in the scope and context it was traced in
/// (`site`), with `prettyTCM (A.mkTBind r xs e)` of a binding `tb` of that
/// expression (`Rules/Term.hs:413-415`) printed at the same site:
///
/// ```haskell
/// IsType_ e -> fsep $
///   pwords "when checking that the expression" ++ [prettyA e] ++ pwords "is a type"
/// ```
///
/// The pair is `(binding, frame)`.  As [`expr_frame`]: nothing is printed
/// inside a submodule, under a non-default printing option or `--cubical`, or
/// for an expression the printer refuses.
pub fn binding_in_is_type_frame(
    st: &mut TCState,
    top_module: Option<ModuleId>,
    site: &PrintSite,
    tb: &a::TypedBinding,
    e: &a::Expr,
    opts: PrintOptions,
) -> Result<(Doc, String), &'static str> {
    printing_as_checked(st, opts)?;
    let mut ps = PrintState::default();
    let env = site_env(st, top_module, site, 0, &mut ps)?;
    no_inserted_lambda(e)?;
    let de = a2c_at(st, &env, opts, &mut ps, e)?;
    let db = {
        let mut a2c = AbsToCon::make_env(
            env.scope.clone(),
            env.taken.clone(),
            a2c_builtins_of(st),
            opts.unicode,
            &mut ps.concrete_names,
        );
        a2c.def_site_files = crate::interaction::abs_to_con::message_def_site_files();
        if opts.print_pattern_synonyms {
        a2c.set_pattern_syns(&st.pattern_syns);
    }
        a2c.hidden_argument_puns = opts.hidden_argument_puns;
        a2c.refuse_metas = !metas_numbered(st);
        a2c.meta_base = crate::interaction::goals::meta_number_base(st);
        ni(a2c.typed_binding_top(tb), "abstractToConcrete")?.pretty()
    };
    one_spelling(&ps)?;
    let mut ws = pwords("when checking that the expression");
    ws.push(de);
    ws.extend(pwords("is a type"));
    Ok((db, render_noted(&fsep(ws))))
}
