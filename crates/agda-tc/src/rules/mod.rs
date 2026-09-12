//! `Agda.TypeChecking.Rules.*`: the elaborator.
//!
//! This module is Wave 4's foundation.  What is here:
//!
//! | upstream | here |
//! |---|---|
//! | `Rules/Term.hs` | [`term`] — `checkExpr`, `isType`, `inferExpr`, lambdas, lets, literals, metas |
//! | `Rules/Application.hs` | [`application`] — `checkApplication`, `inferHead`, `checkArguments` |
//! | `Rules/Decl.hs` | [`decl`] — `checkDecls`, `checkAxiom`, `checkSig`, `checkMutual`, `checkSection`, the post-typing check |
//! | `Rules/Data.hs` | [`data`] — `checkDataDef`, `checkConstructor`, `fitsIn`, `constructs` |
//! | `Rules/Builtin.hs` | [`builtin`] — `coreBuiltins`, `bindBuiltin`, `bindBuiltinNoDef` |
//! | `Rules/Record.hs` | [`record`] — `checkRecDef`, `checkRecordProjections` |
//! | `Rules/LHS.hs` + `Rules/LHS/{Unify,Problem,Implicit,ProblemRest}.hs` | [`lhs`] — `checkLeftHandSide`, the split loop, `unifyIndices` |
//! | `Constraints.hs`'s `checkTypeCheckingProblem` | [`check_type_checking_problem`] |
//! | `MetaVars.hs`'s `postponeTypeCheckingProblem` | [`postpone_type_checking_problem`] |
//!
//! # The calling convention
//!
//! Upstream passes `A.Expr` by value everywhere.  Here the rules take
//! **`&a::Expr` borrowed from the declaration being checked**:
//!
//! ```text
//! pub fn check_expr(tc: &mut Tc<'_>, e: &a::Expr, t: Type) -> TCM<TermId>
//! ```
//!
//! This is the whole answer to §3.6's "defunctionalise `TypeCheckingProblem`,
//! it constrains `Rules/Application.hs`'s signature".  The abstract syntax is
//! an owned tree that `agda-syntax` hands us once and never mutates, so on the
//! hot path there is nothing to intern, nothing to clone and no handle to
//! resolve — the borrow checker enforces for free that nothing retains it.  A
//! handle is minted only where upstream would capture a continuation: at a
//! *postponement*, which is rare.  See [`ExprArena`] and
//! [`crate::monad::state::ExprRef`].
//!
//! Two consequences the design document does not mention:
//!
//! * `Tc<'a>` holds `&'a mut TCState`, so an `&a::Expr` **must not** point into
//!   `TCState`.  It points into the caller's `Vec<a::Declaration>` instead.
//!   That is why [`ExprArena::get`] returns an `Rc<a::Expr>` (a cheap clone of
//!   the handle) rather than a borrow: the resumption path has to let go of the
//!   arena before it can call back into the checker.
//! * `Comparison` threads through every entry point, as upstream's `checkExpr'`
//!   does; `check_expr` is `check_expr_cmp` at `CmpLeq`.
//!
//! # What is deliberately not here
//!
//! `Rules/{Def,LHS,Builtin,Display}.hs`.  Pattern matching and the builtin
//! table are later waves.  `Rules/Decl.hs` *is* here now — see [`decl`] — but
//! only the part that does not need them; everything it cannot check raises
//! `NotImplemented` rather than being skipped.  The harness in
//! `rules/tests.rs` still exists, but it is now a *tally* wrapped around
//! [`decl`] rather than a second implementation of it.
//!
//! `Rules/Data.hs` and `Rules/Record.hs` are here too, in [`data`] and
//! [`record`].  **[`decl`] does not call them yet**: the entry points are
//! [`data::check_data_def`] and [`record::check_rec_def`], and connecting
//! them is the open integration step.  Until it is done, a `data` or `record`
//! definition reaching [`decl`] raises `NotImplemented`, so the gap
//! over-rejects rather than accepting unchecked.  Their own measuring driver
//! lives in `rules/data/tests.rs`, next to them, for the same reason.
//!
//! # An accept that is not a check, and where it is now fixed
//!
//! [`postpone_type_checking_problem`] returns `Ok` with a *meta* standing for
//! an expression that has not been elaborated.  If the blocker is never
//! solved, the problem is never resumed and the expression is never checked —
//! but `check_expr` has already returned `Ok`.
//!
//! That is caught in [`decl::check_solved`], which every declaration goes
//! through via [`decl::in_declaration`].  A meta left holding a
//! [`MetaInstantiation::PostponedTypeCheckingProblem`] at the end of a
//! declaration is now `TypeError::UnsolvedMetas`.
//!
//! **The note that used to be here was wrong about upstream** and the
//! correction is recorded on [`decl`]: Agda 2.9.0's `Rules/Decl.hs` has no
//! `checkSolved`, and `UnsolvedMetaVariables` is a `Warning`, not a
//! `TypeError`.  It is nonetheless a *rejection* (`agda` exits 42 under
//! default flags), so the port raising here is faithful in outcome.

pub mod application;
pub mod builtin;
pub mod data;
pub mod decl;
pub mod def;
pub mod lhs;
pub mod modality;
pub mod record;
pub mod term;
pub mod with;

#[cfg(test)]
mod tests;

use std::rc::Rc;

use agda_syntax::abstract_syntax as a;
use agda_syntax::common::{MetaId, Modality, NamedArg};

use crate::monad::base::{
    Comparison, Judgement, MetaInstantiation, MetaKind, Tc, Teletype, TCErr, TCM, TypeError,
};
use crate::monad::state::{ArgsRef, ExprRef, HeadApp, TypeCheckingProblem};
use crate::syntax_internal::{Blocker, Elim, Persistent, Term, TermId, Tier, Type};

/* -------------------------------------------------------------------------- */
/* The expression arena                                                       */
/* -------------------------------------------------------------------------- */

/// The abstract expressions that postponed [`TypeCheckingProblem`]s refer to.
///
/// # Why an arena at all
///
/// A postponed problem lives inside a [`MetaInstantiation::PostponedTypeCheckingProblem`]
/// and can outlive every stack frame that knew about the expression, so it
/// cannot borrow.  Upstream solves this by capturing the `A.Expr` in a closure,
/// which §3.6 correctly identifies as a retention hazard.  Here the expression
/// is cloned into an append-only arena and the problem holds four bytes.
///
/// # Why `Rc` and not just `Vec<a::Expr>`
///
/// Resuming a problem needs to call `check_expr(tc, &e, t)` with `tc` holding
/// `&mut TCState`, and the arena is *in* `TCState`.  Holding an `Rc` clone of
/// the expression releases the borrow, at the cost of one refcount bump per
/// resumption.  Interning is the only place that clones the tree, and it
/// happens once per postponement.
///
/// # Not journaled
///
/// Append-only and monotone, like the `QName` and range intern tables.  A
/// rolled-back speculative branch leaves an unreferenced entry behind, which is
/// exactly the trade the term arena makes (§2.3).  Rolling it back would be
/// *wrong*, not merely wasteful: a meta created before the mark can hold a
/// handle minted after it.
#[derive(Default)]
pub struct ExprArena {
    exprs: Vec<Rc<a::Expr>>,
    args: Vec<Rc<[NamedArg<a::Expr>]>>,
}

impl std::fmt::Debug for ExprArena {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("ExprArena")
            .field("exprs", &self.exprs.len())
            .field("args", &self.args.len())
            .finish()
    }
}

impl ExprArena {
    #[must_use]
    pub fn new() -> ExprArena {
        ExprArena::default()
    }

    /// Intern an expression.  Clones the tree; call only when postponing.
    pub fn intern(&mut self, e: &a::Expr) -> ExprRef {
        self.exprs.push(Rc::new(e.clone()));
        ExprRef((self.exprs.len() - 1) as u32)
    }

    /// Intern an already-owned expression, without the clone.
    pub fn intern_owned(&mut self, e: a::Expr) -> ExprRef {
        self.exprs.push(Rc::new(e));
        ExprRef((self.exprs.len() - 1) as u32)
    }

    /// Intern an argument list.
    pub fn intern_args(&mut self, args: &[NamedArg<a::Expr>]) -> ArgsRef {
        self.args.push(args.to_vec().into());
        ArgsRef((self.args.len() - 1) as u32)
    }

    /// Read an expression back.  The `Rc` clone releases the `TCState` borrow.
    #[must_use]
    pub fn get(&self, r: ExprRef) -> Rc<a::Expr> {
        Rc::clone(&self.exprs[r.0 as usize])
    }

    /// Read an argument list back.
    #[must_use]
    pub fn get_args(&self, r: ArgsRef) -> Rc<[NamedArg<a::Expr>]> {
        Rc::clone(&self.args[r.0 as usize])
    }

    /// How many expressions have been interned.  A §6.2 counter, and the thing
    /// the "postponement is rare" claim is measured with.
    #[must_use]
    pub fn len(&self) -> usize {
        self.exprs.len()
    }

    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.exprs.is_empty()
    }
}

/* -------------------------------------------------------------------------- */
/* The variable stack                                                         */
/* -------------------------------------------------------------------------- */

/// One entry of [`TCEnv::vars`](crate::monad::base::TCEnv::vars).
///
/// # Why the modality is here and not (only) in the `Dom`
///
/// Upstream's `envContext` is `[Dom (Name, Type)]`, and
/// `applyModalityToContext` rewrites the `Dom`s in place
/// (`fmap inverseApplyModalityButNotQuantity`).  Here the context proper is
/// [`Context`](crate::monad::context::Context), whose `CxEntry` points at an
/// *arena* [`DomId`](crate::syntax_internal::DomId); rewriting it would mean
/// re-allocating domains in a tier this module cannot name, and those `DomId`s
/// are interned into long-lived `ContextId`s.
///
/// So the *divided* modality — the only part of the divided context that any
/// ported rule reads — lives on this stack instead, which is
/// elaborator-private, `Rc`-linked exactly like the context, and free of the
/// arena.  [`modality::apply_modality_to_context`] rewrites it;
/// [`get_var_info`] reads it; `inferHead`'s four guards test it.
///
/// **Divergence**: a reader of a context `Dom`'s `ArgInfo` that is *not* the
/// variable-lookup path sees the *undivided* modality where upstream would see
/// the divided one.  In the ported subset the only such readers are
/// `Context::to_telescope` (used for printing and for the telescope recorded
/// with a meta) and `conversion`'s `Pi` comparison, neither of which is a
/// usability test.  When `Rules/LHS.hs` lands and pattern variables start
/// being *split* on, that list has to be re-checked.
#[derive(Clone, Debug)]
pub enum VarEntry {
    /// A context variable.  `None` for a binder the checker inserted itself
    /// (a hidden lambda, a telescope slot with no user name): it occupies a de
    /// Bruijn slot but no source name can resolve to it.
    Bound {
        name: Option<a::name::NameId>,
        /// The binder's modality, left-divided by every modality we have gone
        /// under since it was bound.
        modality: Modality,
    },
    /// A `let`-bound name.  Occupies *no* de Bruijn slot; resolving it yields
    /// the value directly, as upstream's `envLetBindings` does.
    Let {
        name: a::name::NameId,
        value: Persistent<TermId>,
        ty: Persistent<Type>,
        /// `A.LetBind`'s `arg_info` modality, divided as above.  Upstream keeps
        /// it on the `Dom` in `envLetBindings` and divides it in
        /// `applyModalityToContext'`.
        modality: Modality,
    },
}

/// An `Rc`-linked stack of [`VarEntry`]s, innermost first.
#[derive(Debug)]
pub struct VarStack {
    pub entry: VarEntry,
    pub parent: Option<Rc<VarStack>>,
    /// How many [`VarEntry::Bound`] entries are at or below this node, so that
    /// the de Bruijn index of a hit is `bound_below(parent)`.
    pub bound: u32,
}

impl VarStack {
    pub(crate) fn push(parent: &Option<Rc<VarStack>>, entry: VarEntry) -> Rc<VarStack> {
        let below = parent.as_ref().map_or(0, |p| p.bound);
        let bound = below + u32::from(matches!(entry, VarEntry::Bound { .. }));
        Rc::new(VarStack {
            entry,
            parent: parent.clone(),
            bound,
        })
    }

    /// The entries, innermost first.
    pub(crate) fn to_vec(stack: &Option<Rc<VarStack>>) -> Vec<VarEntry> {
        let mut out = Vec::new();
        let mut cur = stack.clone();
        while let Some(n) = cur {
            out.push(n.entry.clone());
            cur = n.parent.clone();
        }
        out
    }
}

/// What resolving an `A.Var` produced: upstream's `getVarInfo`.
pub struct VarInfo {
    /// The elaborated term the variable stands for.
    pub term: TermId,
    /// Its type, in the *current* context.
    pub ty: Type,
    /// The binder's modality, as divided by the context we are under.
    ///
    /// Upstream `getVarInfo` returns a `Dom Type` and `inferHead` reads the
    /// modality straight off it; here the `Dom` in the context is not divided
    /// (see [`VarEntry`]), so the divided modality travels beside the type.
    pub modality: Modality,
}

/// Enter a scope with one more context variable, recording its abstract name.
///
/// The `Tc::add_context` half is [`crate::monad::context`]'s; the name half is
/// this module's.  Always use this rather than `Tc::add_context` inside the
/// rules, or `A.Var` will stop resolving.
pub fn add_context_var<R>(
    tc: &mut Tc<'_>,
    name: Option<a::name::NameId>,
    entry: crate::monad::context::CxEntry,
    k: impl FnOnce(&mut Tc<'_>) -> R,
) -> R {
    // The binder's own modality, undivided: a variable bound *inside* a
    // divided context is not itself divided (upstream divides `eContext`
    // before `addContext` pushes).
    let modality = {
        let info = tc.st.terms.dom(entry.dom).info;
        tc.st.terms.arg_info(info).modality.clone()
    };
    let vs = VarStack::push(&tc.env.vars, VarEntry::Bound { name, modality });
    tc.add_context(entry, |tc| {
        tc.scoped(|e| e.vars = Some(vs), k)
    })
}

/// `addLetBinding`: bind a name to a *value*, occupying no context slot.
pub fn add_let_binding<R>(
    tc: &mut Tc<'_>,
    name: a::name::NameId,
    value: TermId,
    ty: Type,
    modality: Modality,
    k: impl FnOnce(&mut Tc<'_>) -> R,
) -> R {
    let value = tc.st.terms.promote(value);
    let ty = tc.st.terms.promote_ty(ty);
    let vs = VarStack::push(
        &tc.env.vars,
        VarEntry::Let {
            name,
            value,
            ty,
            modality,
        },
    );
    tc.scoped(|e| e.vars = Some(vs), k)
}

/// `getVarInfo`: resolve an abstract name to a term and its type.
///
/// Returns `None` if the name is not bound, which the caller turns into a
/// scope error (upstream's `__IMPOSSIBLE__`, because the scope checker should
/// have caught it; here it is a real error because the rules can be entered on
/// syntax the ported scope checker produced but the ported rules do not fully
/// understand).
pub fn get_var_info(tc: &mut Tc<'_>, x: &a::name::Name) -> TCM<Option<VarInfo>> {
    let mut cur = tc.env.vars.clone();
    // How many context slots we have walked past.
    let mut idx: u32 = 0;
    while let Some(node) = cur {
        match &node.entry {
            VarEntry::Bound { name: n, modality } => {
                if *n == Some(x.id) {
                    let modality = modality.clone();
                    let Some(e) = tc.env.context.lookup(idx) else {
                        return crate::monad::base::impossible();
                    };
                    let ty = term::dom_type(tc, e.dom);
                    // The entry lives `idx + 1` binders further out.
                    let rho = crate::substitute::raise_s(&mut tc.st.terms, idx + 1);
                    let ty = crate::substitute::apply_subst_type(
                        &mut tc.st.terms,
                        Tier::Scratch,
                        rho,
                        ty,
                    );
                    let term = tc.st.terms.var(Tier::Scratch, idx, &[]);
                    return Ok(Some(VarInfo {
                        term,
                        ty,
                        modality,
                    }));
                }
                idx += 1;
            }
            VarEntry::Let {
                name,
                value,
                ty,
                modality,
            } => {
                if *name == x.id {
                    let modality = modality.clone();
                    let (v, t) = (value.get(), ty.get());
                    let rho = crate::substitute::raise_s(&mut tc.st.terms, idx);
                    let term =
                        crate::substitute::apply_subst_term(&mut tc.st.terms, Tier::Scratch, rho, v);
                    let ty =
                        crate::substitute::apply_subst_type(&mut tc.st.terms, Tier::Scratch, rho, t);
                    return Ok(Some(VarInfo {
                        term,
                        ty,
                        modality,
                    }));
                }
            }
        }
        cur = node.parent.clone();
    }
    Ok(None)
}

/* -------------------------------------------------------------------------- */
/* ExpandHidden                                                               */
/* -------------------------------------------------------------------------- */

/// `ExpandHidden`: should trailing hidden arguments be inserted?
///
/// # Deviation from the Haskell original
///
/// Upstream has three values and `TCEnv` here has a single `expand_last` bit,
/// so `ReallyDontExpandLast` (Agda #3019/#4170: do not insert implicits into
/// arguments of an *existing* meta) is carried as a second bit rather than a
/// third value.  Both bits are read only by `checkArgumentsE`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ExpandHidden {
    ExpandLast,
    DontExpandLast,
    ReallyDontExpandLast,
}

impl ExpandHidden {
    #[must_use]
    pub fn is_dont_expand_last(self) -> bool {
        !matches!(self, ExpandHidden::ExpandLast)
    }
}

/* -------------------------------------------------------------------------- */
/* Head application                                                           */
/* -------------------------------------------------------------------------- */

/// Apply a defunctionalised head to a spine: upstream's `f es` where
/// `f :: Elims -> Term` came out of `inferHead`.
pub fn apply_head(tc: &mut Tc<'_>, h: HeadApp, es: &[Elim]) -> TCM<TermId> {
    Ok(match h {
        HeadApp::Def(x) => tc.st.terms.def(Tier::Scratch, x, es),
        HeadApp::Con { con, drop_pars } => {
            let es = &es[(drop_pars as usize).min(es.len())..];
            tc.st.terms.con(
                Tier::Scratch,
                con,
                agda_syntax::common::ConOrigin::ConOCon,
                es,
            )
        }
        HeadApp::Term(u) => crate::substitute::apply_elims(&mut tc.st.terms, Tier::Scratch, u.get(), es),
    })
}

/* -------------------------------------------------------------------------- */
/* Postponement                                                               */
/* -------------------------------------------------------------------------- */

/// `problemType`: the type of the term a solved problem produces.
#[must_use]
pub fn problem_type(p: &TypeCheckingProblem) -> Type {
    match p {
        TypeCheckingProblem::CheckExpr { ty, .. }
        | TypeCheckingProblem::CheckProjAppToKnownPrincipalArg { ty, .. }
        | TypeCheckingProblem::DoQuoteTerm { ty, .. }
        | TypeCheckingProblem::DisambiguateConstructor { ty, .. } => ty.get(),
        // The *target* type of the application, not the head's type.
        TypeCheckingProblem::CheckArgs { ty1, .. } => ty1.get(),
        TypeCheckingProblem::CheckLambda { target, .. } => target.get(),
    }
}

/// `unblockedTester`: what would have to happen for `t` to stop being blocked.
fn unblocked_tester(tc: &mut Tc<'_>, t: Type) -> TCM<Blocker> {
    let b = crate::reduce::whnf(tc, t.term)?;
    Ok(b.blocker())
}

/// `postponeTypeCheckingProblem_`: postpone until the problem's type unblocks.
pub fn postpone_type_checking_problem_(
    tc: &mut Tc<'_>,
    p: TypeCheckingProblem,
) -> TCM<TermId> {
    let blocker = match &p {
        // Upstream's `unblock` uses the type of the *head* here, not the target.
        TypeCheckingProblem::CheckArgs { ty0, .. } => unblocked_tester(tc, ty0.get())?,
        TypeCheckingProblem::DoQuoteTerm { .. }
        | TypeCheckingProblem::DisambiguateConstructor { .. } => {
            // `__IMPOSSIBLE__` upstream: these are only ever posted with an
            // explicit blocker.
            return crate::monad::base::impossible();
        }
        _ => {
            let t = problem_type(&p);
            unblocked_tester(tc, t)?
        }
    };
    postpone_type_checking_problem(tc, p, blocker)
}

/// `postponeTypeCheckingProblem p unblock`.
///
/// Creates a meta whose instantiation *is* the problem, an alias meta that is
/// returned, a `ValueCmp` tying the two together, and an `UnBlock` constraint.
/// The alias exists so that the problem meta can still be pruned and
/// instantiated (Agda issue #468).
pub fn postpone_type_checking_problem(
    tc: &mut Tc<'_>,
    p: TypeCheckingProblem,
    unblock: Blocker,
) -> TCM<TermId> {
    if unblock.is_always() {
        // "Postponed without blocker" — upstream's `__IMPOSSIBLE__`.
        return crate::monad::base::impossible();
    }
    let t = problem_type(&p);
    let tel = tc.context_telescope();

    let context = tc.intern_context();
    let cl = crate::monad::base::Closure {
        context,
        checkpoint: tc.env.current_checkpoint,
        scope: crate::monad::base::ScopeId(0),
        range: tc.env.cold.range,
        value: p,
    };
    // The variable environment goes with the problem: re-running the
    // *elaborator* needs the `NameId -> slot` map that `get_var_info` reads,
    // and the interned context does not carry it.  See `MetaStore::problems`.
    let vars = tc.env.vars.clone();
    let pcid = tc.st.push_problem_closure(cl, vars);

    let m = crate::meta_vars::new_meta_with(
        tc,
        Judgement::HasType {
            cmp: Comparison::CmpLeq,
            ty: Teletype {
                tel: tel.clone(),
                ty: t,
            },
        },
        MetaKind::Normal,
        MetaInstantiation::PostponedTypeCheckingProblem(pcid),
    )?;

    // The alias we actually return.
    let (_, v) = crate::meta_vars::new_value_meta(tc, t)?;
    let args = crate::telescope::tele_args(&mut tc.st.terms, Tier::Scratch, &tel);
    let mv = tc.st.terms.meta_v(Tier::Scratch, m, &args);
    crate::conversion::compare_term(tc, Comparison::CmpEq, t, v, mv)
        .or_else(|e| match e {
            // The comparison is between two fresh metas; it cannot fail
            // outright, but it can block, and blocking here is not an error.
            TCErr::PatternErr(_) => Ok(()),
            e => Err(e),
        })?;
    crate::constraints::add_constraint(
        tc,
        unblock,
        crate::monad::state::Constraint::UnBlock(m),
    )?;
    Ok(v)
}

/* -------------------------------------------------------------------------- */
/* Resumption                                                                 */
/* -------------------------------------------------------------------------- */

/// `checkTypeCheckingProblem`: the dispatcher §3.6 promised.
///
/// Every arm is a plain data match — no closure is invoked, because none was
/// stored.
pub fn check_type_checking_problem(
    tc: &mut Tc<'_>,
    p: &TypeCheckingProblem,
) -> TCM<TermId> {
    match p {
        TypeCheckingProblem::CheckExpr { cmp, expr, ty } => {
            let e = tc.st.exprs.get(*expr);
            term::check_expr_cmp(tc, *cmp, &e, ty.get())
        }
        TypeCheckingProblem::CheckLambda { cmp, lam, target } => {
            // See the constructor's note: the payload is the rebuilt lambda,
            // so this really is `checkExpr'`.
            let e = tc.st.exprs.get(*lam);
            term::check_expr_cmp(tc, *cmp, &e, target.get())
        }
        TypeCheckingProblem::CheckArgs {
            cmp,
            expand_last,
            head,
            args,
            prefix,
            ty0,
            ty1,
            k,
        } => {
            let hd = tc.st.exprs.get(*head);
            let as_ = tc.st.exprs.get_args(*args);
            let refs: Vec<&NamedArg<a::Expr>> = as_.iter().collect();
            let exph = if *expand_last {
                ExpandHidden::ExpandLast
            } else {
                ExpandHidden::DontExpandLast
            };
            application::check_arguments(
                tc,
                *cmp,
                exph,
                &hd,
                &refs,
                prefix,
                ty0.get(),
                ty1.get(),
                *k,
            )
        }
        TypeCheckingProblem::CheckProjAppToKnownPrincipalArg { .. } => {
            Err(TCErr::NotImplemented("postponed projection application"))
        }
        TypeCheckingProblem::DoQuoteTerm { .. } => {
            Err(TCErr::NotImplemented("postponed quoteTerm"))
        }
        TypeCheckingProblem::DisambiguateConstructor { .. } => {
            Err(TCErr::NotImplemented("postponed constructor disambiguation"))
        }
    }
}

/// `solveConstraint_ (UnBlock m)` for a meta holding a postponed problem.
///
/// Called from [`crate::constraints`].  Runs the problem and solves the meta
/// with the result, exactly as upstream's `UnBlock` arm does.
pub fn solve_postponed(tc: &mut Tc<'_>, m: MetaId, pcid: crate::monad::state::ProblemClosureId) -> TCM<()> {
    let cl = tc.st.problem_closure(pcid).clone();
    // `enterClosure`: the context comes back through the `UnBlock` constraint's
    // own closure, but the *names* do not — they are not in a `ContextId`.
    // Without them the re-run elaborator reports "variable x is not in scope"
    // for every `A.Var` in the postponed expression; that is what refused
    // `primComp` and `primTransp` in `Agda.Primitive.Cubical`, whose declared
    // types both mention a binder from an enclosing telescope.
    let vars = tc.st.problem_vars(pcid);
    let v = tc.scoped(|e| e.vars = vars, |tc| check_type_checking_problem(tc, &cl.value))?;
    // ```haskell
    // tel <- getContextTelescope
    // v   <- liftTCM $ checkTypeCheckingProblem prob
    // assignTerm m (telToArgs tel) v
    // ```
    //
    // **`telToArgs tel`, not `[]`.**  The meta `postponeTypeCheckingProblem`
    // created carries the whole context as its telescope, so a solution
    // assigned with an empty one is stored unabstracted: instantiating
    // `_x a b` then *applies* the body to `a b` instead of substituting them,
    // and `Set (ℓ i)` came back as `Set (ℓ i ℓ i)`.  That never fired before
    // because a postponed problem in a non-empty context could not reach here
    // at all — the re-run elaborator lost its variable names first.
    let tel = tc.context_telescope();
    let args = crate::meta_vars::tele_to_args(tc, &tel);
    crate::meta_vars::assign_term(tc, m, &args, v)
}

/* -------------------------------------------------------------------------- */
/* Shared helpers                                                             */
/* -------------------------------------------------------------------------- */

/// `mustBePi`: view a type as a function type, forcing it if necessary.
///
/// Returns `(dom, cod)` of the `Pi`, or raises `ShouldBePi`.
pub fn must_be_pi(
    tc: &mut Tc<'_>,
    t: Type,
) -> TCM<(crate::syntax_internal::DomId, crate::syntax_internal::Abs<Type>)> {
    let b = crate::reduce::whnf(tc, t.term)?;
    let blocker = b.blocker();
    let head = b.ignore();
    let s = crate::conversion::sorts::reduce_sort(tc, t.sort)?.ignore();
    match tc.st.terms.term(head) {
        Term::Pi(d, c) => Ok((d, c)),
        _ => {
            if !blocker.is_never() && !blocker.is_always() {
                return crate::monad::base::pattern_violation(blocker);
            }
            let ty = tc.st.terms.promote_ty(Type { sort: s, term: head });
            type_error(tc, TypeError::ShouldBePi(ty))
        }
    }
}

/// Raise a [`TypeError`] with the current call stack and range attached.
pub fn type_error<T>(tc: &mut Tc<'_>, kind: TypeError) -> TCM<T> {
    let context = tc.intern_context();
    Err(TCErr::TypeError(Box::new(
        crate::monad::base::TypeErrorData {
            call: tc.env.call.clone(),
            range: tc.env.cold.range,
            context,
            checkpoint: tc.env.current_checkpoint,
            kind,
        },
    )))
}

/// A `GenericError`, for the many upstream constructors this wave does not
/// carry structurally.
pub fn generic_error<T>(tc: &mut Tc<'_>, msg: impl Into<Box<str>>) -> TCM<T> {
    type_error(tc, TypeError::GenericError(msg.into()))
}

/// `promote`: move a term to the persistent tier so it can be stored.
pub fn persist(tc: &mut Tc<'_>, t: TermId) -> Persistent<TermId> {
    tc.st.terms.promote(t)
}
