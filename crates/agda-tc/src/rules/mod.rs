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
//! This is the whole answer to "defunctionalise `TypeCheckingProblem`,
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
pub mod proj_app;
pub mod builtin;
pub mod builtin_reflection;
pub mod coinduction;
pub mod cubical_args;
pub mod data;
pub mod data_comp;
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
/// which is a retention hazard.  Here the expression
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
/// exactly the trade the term arena makes.  Rolling it back would be
/// *wrong*, not merely wasteful: a meta created before the mark can hold a
/// handle minted after it.
#[derive(Default)]
pub struct ExprArena {
    exprs: Vec<Rc<a::Expr>>,
    args: Vec<Rc<[NamedArg<a::Expr>]>>,
    /// Postponed function definitions (`CheckFunDef i q cs`).
    fundefs: Vec<Rc<(a::DefInfo, a::name::QName, Vec<a::Clause>)>>,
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

    /// Where the three tables stand, for [`ExprArena::truncate`].
    #[must_use]
    pub fn lens(&self) -> (usize, usize, usize) {
        (self.exprs.len(), self.args.len(), self.fundefs.len())
    }

    /// Drop what was interned since `len` was read: the postponed problems
    /// that referred to it are gone (a module taken back out of the state).
    pub fn truncate(&mut self, len: (usize, usize, usize)) {
        self.exprs.truncate(len.0);
        self.args.truncate(len.1);
        self.fundefs.truncate(len.2);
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

    /// Intern a postponed function definition (`CheckFunDef i q cs`).
    pub fn intern_fundef(
        &mut self,
        i: &a::DefInfo,
        q: &a::name::QName,
        cs: &[a::Clause],
    ) -> u32 {
        self.fundefs.push(Rc::new((i.clone(), q.clone(), cs.to_vec())));
        (self.fundefs.len() - 1) as u32
    }

    /// Read a postponed function definition back.
    #[must_use]
    pub fn get_fundef(&self, r: u32) -> Rc<(a::DefInfo, a::name::QName, Vec<a::Clause>)> {
        Rc::clone(&self.fundefs[r as usize])
    }

    /// Read an argument list back.
    #[must_use]
    pub fn get_args(&self, r: ArgsRef) -> Rc<[NamedArg<a::Expr>]> {
        Rc::clone(&self.args[r.0 as usize])
    }

    /// How many expressions have been interned.  A statistics counter, and the thing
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
        /// `Some(cp)` iff the binding is an **instance** (`let instance x =
        /// …`, upstream's `isInstance (dom ^. dInfo)`), with `cp` the
        /// checkpoint current when it was bound.
        ///
        /// `initialInstanceCandidates`' `getContextCands` offers every such
        /// binding as a candidate (`InstanceArguments.hs:166`), reading it
        /// through `getOpen`, i.e. `checkpointSubstitution cp`.  The checkpoint
        /// is what makes that lookup independent of how the [`VarStack`] and
        /// the context line up: instance search runs inside `insidePi` and
        /// inside re-woken constraint closures, where counting `Bound` entries
        /// would be off.
        instance: Option<crate::monad::base::CheckpointId>,
        /// `Some(cp)` when `value` and `ty` are relative to the checkpoint
        /// `cp` rather than to the position of this entry on the stack: read
        /// through `checkpointSubstitution cp`, upstream's `getOpen` on an
        /// `envLetBindings` entry.  Set by `rules::def::flatten_gamma`, whose
        /// clauses are checked in the top context (`unsafeInTopContext`,
        /// `Rules/LHS.hs:860`, which keeps the let bindings) and whose
        /// right-hand side is re-entered under `paramSub`; counting `Bound`
        /// entries no longer locates the binding there.
        open_at: Option<crate::monad::base::CheckpointId>,
        /// `letOrigin == Inserted`: an as-pattern's binding (`bindAsPatterns`,
        /// `Rules/LHS.hs:593`), as opposed to `UserWritten` (a `let`, a
        /// `using`, a let-pattern's variables).  A with-function inherits
        /// only the user-written lets its parent clause made
        /// (`Rules/Def.hs:1146-1148`); see `ColdEnv::clause_entry_depth`.
        inserted: bool,
    },
}

/// The variable environment a constraint was made in, kept with it.
///
/// Upstream's `Closure` holds the whole `TCEnv`, whose context names every
/// binder; this port's context entries carry no abstract `Name`, which lives
/// on the [`VarStack`] instead, so `enterClosure` has to restore that too.
/// A tactic constraint (`UnquoteTactic`) re-run after the declaration that
/// made it reads the names off it (`getContextNames'`, reflection's
/// `toAbstract`).  Compared by identity: it is a snapshot, never inspected.
#[derive(Clone, Default)]
pub struct VarsSnapshot(pub Option<Rc<VarStack>>);

impl PartialEq for VarsSnapshot {
    fn eq(&self, other: &Self) -> bool {
        match (&self.0, &other.0) {
            (None, None) => true,
            (Some(a), Some(b)) => Rc::ptr_eq(a, b),
            _ => false,
        }
    }
}

impl std::fmt::Debug for VarsSnapshot {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("VarsSnapshot")
    }
}

/// An `Rc`-linked stack of [`VarEntry`]s, innermost first.
#[derive(Debug)]
pub struct VarStack {
    pub entry: VarEntry,
    pub parent: Option<Rc<VarStack>>,
    /// How many [`VarEntry::Bound`] entries are at or below this node, so that
    /// the de Bruijn index of a hit is `bound_below(parent)`.
    pub bound: u32,
    /// The context length when the entry was pushed: for a `Bound` entry its
    /// de Bruijn *level*, for a `Let` the number of binders it sits under.
    ///
    /// The checker also extends the context without naming the binder (the
    /// conversion checker under a `Pi` or `λ`, `insidePi`, …), where
    /// upstream's context entry still carries a name.  Counting `Bound`
    /// entries then misplaces every name above the gap; the level does not.
    /// Read by reflection's `getContextNames'`
    /// ([`crate::reflection::to_abstract::Vars::from_context`]).
    pub pos: u32,
}

impl VarStack {
    /// Push, assuming the stack is aligned with the context (the level is the
    /// number of `Bound` entries below).
    pub(crate) fn push(parent: &Option<Rc<VarStack>>, entry: VarEntry) -> Rc<VarStack> {
        let below = parent.as_ref().map_or(0, |p| p.bound);
        VarStack::push_at(parent, entry, below)
    }

    /// Push with an explicit level ([`VarStack::pos`]).
    pub(crate) fn push_at(
        parent: &Option<Rc<VarStack>>,
        entry: VarEntry,
        pos: u32,
    ) -> Rc<VarStack> {
        let below = parent.as_ref().map_or(0, |p| p.bound);
        let bound = below + u32::from(matches!(entry, VarEntry::Bound { .. }));
        Rc::new(VarStack {
            entry,
            parent: parent.clone(),
            bound,
            pos,
        })
    }

    /// The entries with their levels, innermost first.
    pub(crate) fn to_vec_pos(stack: &Option<Rc<VarStack>>) -> Vec<(VarEntry, u32)> {
        let mut out = Vec::new();
        let mut cur = stack.clone();
        while let Some(n) = cur {
            out.push((n.entry.clone(), n.pos));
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
    let pos = tc.env.context.len() as u32;
    let vs = VarStack::push_at(&tc.env.vars, VarEntry::Bound { name, modality }, pos);
    tc.add_context(entry, |tc| {
        tc.scoped(|e| e.vars = Some(vs), k)
    })
}

/// `addLetBinding`: bind a name to a *value*, occupying no context slot.
///
/// `is_instance` is `isInstance info` of the binding's `ArgInfo`: such a
/// binding is an instance candidate (see [`VarEntry::Let`]'s `instance`).
pub fn add_let_binding<R>(
    tc: &mut Tc<'_>,
    name: a::name::NameId,
    value: TermId,
    ty: Type,
    modality: Modality,
    is_instance: bool,
    k: impl FnOnce(&mut Tc<'_>) -> R,
) -> R {
    let value = tc.st.terms.promote(value);
    let ty = tc.st.terms.promote_ty(ty);
    let instance = is_instance.then_some(tc.env.current_checkpoint);
    let vs = VarStack::push_at(
        &tc.env.vars,
        VarEntry::Let {
            name,
            value,
            ty,
            modality,
            instance,
            open_at: None,
            inserted: false,
        },
        tc.env.context.len() as u32,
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
                    // `RAGDA_VARSTACK_AUDIT`: report a name resolved while the
                    // variable stack's `Bound` count differs from the context
                    // length -- the symptom of a context extension that did
                    // not push its `VarEntry`s (920482a8's wrong accept), which
                    // shifts every resolved index.  A diagnostic only: an
                    // outer context entry without a stack entry is harmless and
                    // trips it too.  Held on all of test/Succeed and test/Fail.
                    static AUDIT: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
                    if *AUDIT.get_or_init(|| std::env::var_os("RAGDA_VARSTACK_AUDIT").is_some()) {
                        let b = tc.env.vars.as_ref().map_or(0, |n| n.bound);
                        let l = tc.env.context.len();
                        if b != l {
                            eprintln!(
                                "VARSTACK-AUDIT bound={b} ctx={l} idx={idx}\n{}",
                                std::backtrace::Backtrace::force_capture()
                            );
                        }
                    }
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
                open_at,
                ..
            } => {
                if *name == x.id {
                    let modality = modality.clone();
                    let (v, t) = (value.get(), ty.get());
                    let rho = match open_at {
                        // `getOpen`: the checkpoint substitution, which also
                        // carries a flattened system's `paramSub`.
                        Some(cp) => match tc.checkpoint_substitution_opt(*cp) {
                            Some(s) => s,
                            None => {
                                return Err(crate::monad::base::TCErr::NotImplemented(
                                    "a `let`-bound name used where its checkpoint is not \
                                     in scope (a flattened system's left-hand side, before \
                                     paramSub is entered)",
                                ))
                            }
                        },
                        None => crate::substitute::raise_s(&mut tc.st.terms, idx),
                    };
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
    let red = tc
        .st
        .side
        .intern_red_env(crate::monad::base::RedEnv::of(&tc.env));
    let cl = crate::monad::base::Closure {
        red,
        allowed: tc.env.allowed_reductions,
        context,
        checkpoint: tc.env.current_checkpoint,
        scope: crate::monad::base::ScopeId(0),
        range: tc.closure_range(),
        value: p,
    };
    // The variable environment goes with the problem: re-running the
    // *elaborator* needs the `NameId -> slot` map that `get_var_info` reads,
    // and the interned context does not carry it.  See `MetaStore::problems`.
    let vars = tc.env.vars.clone();
    let pcid = tc.st.push_problem_closure(cl, vars, tc.env.flags.solving_constraints());
    crate::interaction::highlighting::remember_problem_range(tc, pcid.0);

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
    // `i <- createMetaInfo' DontRunMetaOccursCheck` (`MetaVars.hs:634`).
    crate::meta_vars::dont_run_meta_occurs_check(tc, m);

    // The alias we actually return.
    // `(_, v) <- newValueMeta DontRunMetaOccursCheck CmpLeq t` (`MetaVars.hs:655`), eta-expanding.
    let (v_meta, v) = crate::meta_vars::new_value_meta_eta(tc, t)?;
    crate::meta_vars::dont_run_meta_occurs_check(tc, v_meta);
    let args = crate::telescope::tele_args(&mut tc.st.terms, Tier::Scratch, &tel);
    let mv = tc.st.terms.meta_v(Tier::Scratch, m, &args);
    // ```haskell
    // cmp <- buildProblemConstraint_ (unblockOnMeta m) (ValueCmp CmpEq (AsTermsOf t) v (MetaV m es))
    // listenToMeta (CheckConstraint i cmp) m
    // ```
    //
    // **Parked on `m`, not run now.**  Comparing the two fresh metas at once
    // let the unifier pick its own direction, and `m := v` left the problem
    // meta instantiated before its `UnBlock` ran: `solveConstraint_ (UnBlock
    // m)`'s `InstV{} -> __IMPOSSIBLE__` (`Succeed/Issue468`, the issue the
    // alias exists for).  It is a listener on `m`
    // (`constraints::listen_to_meta`): it runs when the problem's own
    // solution is assigned to `m`, and then solves the alias.
    let ty = tc.st.terms.promote_ty(t);
    let lhs = tc.st.terms.promote(v);
    let rhs = tc.st.terms.promote(mv);
    crate::constraints::listen_to_meta(
        tc,
        m,
        crate::monad::state::Constraint::ValueCmp {
            cmp: Comparison::CmpEq,
            as_kind: crate::monad::state::CompareAsKind::TermsOf,
            ty,
            lhs,
            rhs,
        },
    )?;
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

/// `checkTypeCheckingProblem`: the dispatcher.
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
        TypeCheckingProblem::CheckProjAppToKnownPrincipalArg {
            cmp,
            head,
            args,
            ty,
            k,
            v0,
            pt,
            vargs,
            ta,
        } => {
            let hd = tc.st.exprs.get(*head);
            let as_ = tc.st.exprs.get_args(*args);
            let refs: Vec<&NamedArg<a::Expr>> = as_.iter().collect();
            crate::rules::proj_app::check_proj_app_to_known_principal_arg(
                tc,
                *cmp,
                &hd,
                &refs,
                ty.get(),
                *k as usize,
                v0.get(),
                pt.get(),
                (vargs.to_vec(), ta.get()),
            )
        }
        // `DoQuoteTerm cmp v t -> doQuoteTerm cmp v t` (`Constraints.hs`).
        TypeCheckingProblem::DoQuoteTerm { cmp, term, ty } => {
            term::do_quote_term(tc, *cmp, term.get(), ty.get())
        }
        // `DisambiguateConstructor bcd cont -> disambiguateConstructor' bcd cont`.
        TypeCheckingProblem::DisambiguateConstructor { cmp, head, args, ty } => {
            let hd = tc.st.exprs.get(*head);
            let as_ = tc.st.exprs.get_args(*args);
            let refs: Vec<&NamedArg<a::Expr>> = as_.iter().collect();
            let a::Expr::Con(c) = term::scoped_expr(&hd) else {
                return crate::monad::base::impossible();
            };
            let c = c.clone();
            application::check_ambiguous_constructor_application(
                tc,
                *cmp,
                &c,
                &hd,
                &refs,
                ty.get(),
            )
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
    // `enterClosure cl`'s `envRange` (`Constraints.hs:312`) too, off an
    // interaction load (which keeps its own, unchanged, ranges).
    let display = tc.st.display.as_deref().is_some_and(|d| d.record_sites);
    // `enterClosure cl` is `withEnv (clEnv cl)` (`Monad/Closure.hs`), the
    // whole environment of the postponement, `envSolvingConstraints`
    // included.  `withConstraint` (`Constraints.hs:330`) keeps the solver's
    // own flag around the `UnBlock` constraint, but this inner closure puts
    // back the one the problem was postponed under: a problem postponed
    // from ordinary checking resumes *not* solving constraints, so a meta it
    // solves wakes and re-solves its constraints at once
    // (`wakeupConstraints`, `solveAwakeConstraints`) rather than leave them
    // awake for the solver's loop.  The reflection primitive `noConstraints`
    // sees the difference: resumed with the flag set, everything its
    // `unify` postponed and then unblocked was still unsolved when it
    // looked (1lab's solver macros, `Cat.Functor.Hom.Displayed`).
    let solving = tc.st.problem_solving_constraints(pcid);
    // ... and its `envHighlightingRange`, at the `Interactive` level.
    let hl_range = match crate::interaction::highlighting::problem_highlighting_range(tc, pcid.0) {
        Ok(r) => r,
        Err(()) => None,
    };
    let v = tc.scoped(
        |e| {
            e.vars = vars;
            e.flags.set_solving_constraints(solving);
            if let Some(r) = hl_range {
                std::rc::Rc::make_mut(&mut e.cold).highlighting_range = r;
            }
        },
        |tc| {
            if display {
                check_type_checking_problem(tc, &cl.value)
            } else {
                tc.enter_closure_range(cl.range, |tc| check_type_checking_problem(tc, &cl.value))
            }
        },
    )?;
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
    match tc.st.terms.view(head) {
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
            range: tc.error_cold_range(),
            context,
            checkpoint: tc.env.current_checkpoint,
            site: 0,
            kind,
        },
    )))
}

/// Raise a [`PatSynError`] the way upstream's `TCM` raises it.
///
/// `NotInScope` is `lookupSinglePatternSyn`'s `notInScopeError`, which
/// upstream cannot reach (the scope checker resolved the name to a synonym it
/// had stored).  Here it means the store the driver handed over is missing a
/// definition, i.e. a gap in this build; it is refused, not reported.
///
/// [`PatSynError`]: agda_syntax::abstract_syntax::pattern_synonyms::PatSynError
pub fn pat_syn_error<T>(
    tc: &mut Tc<'_>,
    e: agda_syntax::abstract_syntax::pattern_synonyms::PatSynError,
) -> TCM<T> {
    use agda_syntax::abstract_syntax::pattern_synonyms::PatSynError as E;
    match e {
        E::NotInScope(..) => Err(TCErr::NotImplemented(
            "a pattern synonym with no stored definition (lookupSinglePatternSyn)",
        )),
        E::CannotResolveAmbiguous(x) => {
            type_error(tc, TypeError::CannotResolveAmbiguousPatternSynonym(Box::new(x)))
        }
        E::BadArguments(x) => type_error(tc, TypeError::BadArgumentsToPatternSynonym(Box::new(x))),
        E::TooFewArguments(x) => {
            type_error(tc, TypeError::TooFewArgumentsToPatternSynonym(Box::new(x)))
        }
    }
}

/// `lookupPatternSyn` (`TypeChecking/Monad/State.hs:579`).
pub fn lookup_pattern_syn(
    tc: &mut Tc<'_>,
    x: &a::name::AmbiguousQName,
) -> TCM<a::PatternSynDefn> {
    let r = {
        let st = &*tc.st;
        let lookup = |q: &a::name::QName| st.lookup_single_pattern_syn(q);
        agda_syntax::abstract_syntax::pattern_synonyms::lookup_pattern_syn(&lookup, x)
    };
    match r {
        Ok(d) => Ok(d),
        Err(e) => pat_syn_error(tc, e),
    }
}

/// `expandPatternSynonyms` on a list of named-argument patterns
/// (`TypeChecking/Patterns/Abstract.hs:66`, through the `[a]`, `Arg` and
/// `Named` instances).  The callers are upstream's: `checkClauseLHS`
/// (`Rules/Def.hs:701`), `stripWithClausePatterns` (`With.hs:372`) and the
/// `LetPatBind` arm of `checkLetBinding'` (`Rules/Term.hs:2018`).
///
/// `raiseWarningsOnUsage` is not run on the synonym's names; that is a
/// `WARNING_ON_USAGE` warning, and this build does not raise those for any
/// name.
pub fn expand_pattern_synonyms(
    tc: &mut Tc<'_>,
    ps: Vec<NamedArg<a::Pattern>>,
) -> TCM<Vec<NamedArg<a::Pattern>>> {
    use agda_syntax::abstract_syntax::pattern_synonyms as ps_;
    if !ps.iter().any(|p| ps_::mentions_pattern_synonym(&p.thing.thing)) {
        return Ok(ps);
    }
    let r = {
        let st = &*tc.st;
        let lookup = |q: &a::name::QName| st.lookup_single_pattern_syn(q);
        ps_::expand_pattern_synonyms_args(&lookup, ps)
    };
    match r {
        Ok(ps) => Ok(ps),
        // `A.PatternSynP i x as -> setCurrentRange i $ do …`
        // (`TypeChecking/Patterns/Abstract.hs:69`).
        Err((r, e)) => {
            tc.trace_range(crate::monad::base::CallRange::of(r), |tc| pat_syn_error(tc, e))
        }
    }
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
