//! `Agda.TypeChecking.Rules.Term`: `checkExpr` and friends.
//!
//! # Coverage
//!
//! What [`check_expr`] handles: variables, `let`-bound names, defined
//! constants, constructors, literals (when the `BUILTIN` name is findable —
//! see [`lit_type`]), `Set`/`Prop`/`SSet` at every size and with a level
//! argument, `_` and `?`, application, lambda (domain-free and domain-full,
//! single- and multi-binder, with implicit insertion), `Pi`, `Fun`, `let`, and
//! `.e` under an irrelevant context, and the **pattern-matching lambda**
//! (`λ where`), whose body lives in
//! [`crate::rules::def::check_extended_lambda`] because it is checked as a
//! generated definition rather than as an expression.
//!
//! What it does **not** handle, each with an explicit
//! [`TCErr::NotImplemented`]: `with`-applications, record expressions and
//! updates, `record where`, absurd lambdas, pattern synonyms,
//! macros, quoting and unquoting, generalisation, projections (ambiguous or
//! not), path lambdas, and `@tactic` attributes.  These are `Rules/Record.hs`,
//! `Rules/LHS.hs`, `Rules/Builtin.hs` and the reflection machinery, i.e. later
//! waves.
//!
//! # Deviations from the Haskell original
//!
//! * The expression is borrowed, not owned; see [`crate::rules`].
//! * `setScope` installs only what the type checker reads of the scope
//!   ([`set_scope`]); `localScope` is [`local_scope`].
//! * `checkLambda` accepts a multi-name `TBind` by recursing over the names
//!   rather than dispatching to `dontUseTargetType`, which upstream is forced
//!   into by the shape of `useTargetType`.  This is strictly more coverage and
//!   the same semantics: the abstract domain expression is re-checked in each
//!   extended context, which is what the raising in `namedBindsToTel1` does.
//! * Irrelevance, erasure, cohesion and polarity are checked on variable use —
//!   upstream's four `unless (usable…)` guards in `inferHead` — and on
//!   *definition* use — upstream's `checkModality` in `inferDef`.  Both live in
//!   [`crate::rules::modality`], together with the `applyModalityToContext` /
//!   `workOnTypes` machinery they depend on.  The definition-use half was
//!   missing and **unsound** until `Rules/Decl` landed
//!   [`Definition::modality`](crate::monad::state::Definition::modality); see
//!   [`crate::rules::modality::check_definition_modality`].



use agda_syntax::abstract_syntax as a;
use crate::syntax_internal::{Tele, Telescope};
use agda_syntax::common::{
    self, Hiding, LensHiding, NamedArg,
};
use agda_syntax::literal::Literal;
use agda_utils::Symbol;

use crate::monad::base::{Call, Comparison, Tc, TCErr, TCM, TypeError};
use crate::monad::context::CxEntry;
use crate::monad::state::Defn;
use crate::rules::{
    add_context_var, add_let_binding, generic_error, type_error,
};
use crate::syntax_internal::{
    Abs, Dom, DomId, LevelId, SortId, Term, TermId, Tier, Type, Univ,
};

/* -------------------------------------------------------------------------- */
/* Scope stripping                                                            */
/* -------------------------------------------------------------------------- */

/// `setScope` (`Monad/State.hs:158`), as far as the type checker reads the
/// scope: its in-scope set, for instance search's `isNameInScope`.  See
/// [`crate::monad::state::TCState::scope_in_scope`].
pub fn set_scope(tc: &mut Tc<'_>, s: &agda_syntax::scope::base::ScopeInfo) {
    tc.st.install_scope(s);
    // The rest of the scope, for an interaction load only: see
    // `crate::monad::state::DisplaySites`.
    if let Some(d) = tc.st.display.as_deref_mut() {
        if d.print_sites {
            d.scopes.push(std::rc::Rc::new(s.clone()));
            d.current = crate::monad::base::ScopeId(d.scopes.len() as u32);
        }
    }
    // The scope an error site records, while a failed declaration is checked
    // again for its error's body (`crate::error_pretty::ErrorRecords::scope`).
    if tc.st.printing.errors.is_some() {
        let saved = tc.st.saved_scope();
        if let Some(e) = tc.st.printing.errors.as_deref_mut() {
            e.scope = saved;
        }
    }
}

/// [`save_scope`]'s answer.
pub(crate) struct ScopeState {
    installed: crate::monad::state::SavedScope,
    display: crate::monad::base::ScopeId,
    /// `crate::error_pretty::ErrorRecords::scope`, while there is one.
    printing: Option<crate::monad::state::SavedScope>,
}

/// The scope state [`set_scope`] writes, saved for `localScope`.
pub(crate) fn save_scope(tc: &Tc<'_>) -> ScopeState {
    ScopeState {
        installed: tc.st.saved_scope(),
        display: tc.st.display.as_deref().map_or(crate::monad::base::ScopeId(0), |d| d.current),
        printing: tc.st.printing.errors.as_deref().map(|e| e.scope.clone()),
    }
}

/// Undo [`save_scope`].
pub(crate) fn restore_scope(tc: &mut Tc<'_>, saved: ScopeState) {
    tc.st.swap_scope(saved.installed);
    if let Some(d) = tc.st.display.as_deref_mut() {
        d.current = saved.display;
    }
    if let (Some(s), Some(e)) = (saved.printing, tc.st.printing.errors.as_deref_mut()) {
        e.scope = s;
    }
}

/// `localScope` (`Monad/State.hs:192`): discard any change `k` makes to the
/// installed scope.
///
/// ```haskell
/// localScope m = do
///   scope <- getScope
///   x <- m
///   setScope scope
///   return x
/// ```
///
/// As upstream, the scope is put back only when `k` returns: an error leaves
/// what `k` installed.  (The printing scope of
/// [`crate::error_pretty::local_display_scope`] is put back either way, as it
/// was before this was ported.)
///
/// Without it the scope of the last sub-expression checked stays installed,
/// and an instance argument inserted after that sub-expression is searched
/// for in the sub-expression's scope: `f (let open M a in a)` found the
/// instance `M a` brings into scope for `f`'s trailing `⦃ c : K A ⦄`.
#[inline]
pub(crate) fn local_scope<R>(tc: &mut Tc<'_>, k: impl FnOnce(&mut Tc<'_>) -> TCM<R>) -> TCM<R> {
    let saved = tc.st.saved_scope();
    // The scope an interaction load prints in (`DisplaySites::current`) is
    // `getScope` too: put back with the rest.  Without it a warning raised
    // after a constructor's type was checked was printed in that type's
    // scope (inside the data type's module, its constructors not yet bound:
    // `test/Fail/Negative1`'s `NotStrictlyPositive`).
    let display = tc.st.display.as_deref().map(|d| d.current);
    let r = crate::error_pretty::local_display_scope(tc, k);
    if r.is_ok() {
        tc.st.swap_scope(saved);
        if let (Some(c), Some(d)) = (display, tc.st.display.as_deref_mut()) {
            d.current = c;
        }
    }
    r
}

/// `scopedExpr` (`Rules/Term.hs:1478`): strip the scope annotations *and*
/// install the innermost one with `setScope`.
///
/// ```haskell
/// scopedExpr (A.ScopedExpr scope e) = setScope scope >> scopedExpr e
/// scopedExpr (A.Qualified mod e)    = scopedExpr e
/// scopedExpr e                      = return e
/// ```
///
/// Use this exactly where upstream calls `scopedExpr` (`checkExpr'`,
/// `isTypeEqualTo`, the hole case of `checkNamedArg`); everywhere else
/// upstream only *looks through* the annotation, which is [`scoped_expr`].
pub fn scoped_expr_set<'e>(tc: &mut Tc<'_>, mut e: &'e a::Expr) -> &'e a::Expr {
    loop {
        match e {
            a::Expr::ScopedExpr(s) => {
                set_scope(tc, &s.scope);
                e = &s.expr;
            }
            a::Expr::Qualified(q) => e = &q.expr,
            _ => return e,
        }
    }
}

/// Strip the scope annotations the scope checker left, without installing
/// them (upstream's `unScope` and pattern matches that look through
/// `ScopedExpr`).  [`scoped_expr_set`] is `scopedExpr`.
#[must_use]
pub fn scoped_expr(mut e: &a::Expr) -> &a::Expr {
    loop {
        match e {
            a::Expr::ScopedExpr(s) => e = &s.expr,
            a::Expr::Qualified(q) => e = &q.expr,
            _ => return e,
        }
    }
}

/* -------------------------------------------------------------------------- */
/* The sort kit                                                               */
/* -------------------------------------------------------------------------- */

/// `UnivSize`: is this universe name small (`Set ℓ`) or large (`Setω`)?
/// One type with the builtin table's [`crate::monad::builtin::SortKit`].
pub use crate::syntax_internal::UnivSize;

/// `SortKit{ isNameOfUniv } <- sortKit` followed by `isNameOfUniv x`: is this
/// the name of `Prop`, `Set` or `SSet` (or their `ω` forms)?
///
/// Upstream asks the `BUILTIN` table (`Rules/Term.hs:120`,
/// `Rules/Application.hs:260`/`:422`), and so does this: a universe is the
/// name bound by `BUILTIN TYPE`/`PROP`/`STRICTSET`/`SETOMEGA`/`PROPOMEGA`/
/// `STRICTSETOMEGA`, compared by identity.  `sortKit` is fallible
/// (`Monad/Builtin.hs:606`): under `--no-load-primitives` a file that has not
/// bound all six yet gets the `NoBindingForBuiltin` error upstream raises.
///
/// This used to match on the *shape* of the name (base name `Set`/`Prop`/
/// `SSet`, innermost module `Primitive`), because the builtin table had not
/// been ported.  That would have taken a user's `Foo.Primitive.Set` postulate for a
/// universe and did not recognise 1lab's `{-# BUILTIN TYPE Type #-}` at all.
pub fn is_name_of_univ(tc: &Tc<'_>, q: &a::name::QName) -> TCM<Option<(UnivSize, Univ)>> {
    let kit = crate::monad::builtin::sort_kit(tc)?;
    // `isNameOfUniv`'s guard order (`Monad/Builtin.hs:588`), via the
    // already-interned handle: a name that was never interned is no builtin.
    Ok(tc
        .st
        .terms
        .qnames()
        .lookup(q)
        .and_then(|id| kit.is_name_of_univ(id)))
}

/// `univChecks` (`Rules/Application.hs:1614`):
///
/// ```haskell
/// univChecks :: Univ -> TCM ()
/// univChecks = \case
///   UProp -> unlessM isPropEnabled $ typeError NeedOptionProp
///   UType -> pure ()
///   USSet -> unlessM isTwoLevelEnabled $ typeError NeedOptionTwoLevel
/// ```
///
/// # Where it goes, and why every one of the three sites needs it
///
/// Upstream calls this at exactly three places, and they are **all** of the
/// places where [`is_name_of_univ`] has just said yes:
///
/// * `isType_`'s `A.Def' x suffix` arm (`Rules/Term.hs:150`) — `A : Prop`;
/// * `isType_`'s `A.App` arm (`Rules/Term.hs:161`) — `A : Prop ℓ`, ahead of
///   the `hasUniversePolymorphism` guard already transcribed there;
/// * `inferUniv` (`Rules/Application.hs:1608`), which both `checkUniv` and
///   the inference path go through — a universe in *term* position, e.g.
///   `f Prop` or `X = Prop`.
///
/// Ported at the corresponding three: [`is_type_go`]'s two arms and
/// `rules::application::univ_sort`.  The third is not decoration: without it
/// `_ = Prop` under `--no-prop` is a universe in term position and never
/// passes through `isType_` at all.  `scripts/prim-import-oracle.sh`'s
/// `RejPropTerm` is that spelling and fails if this is called only from
/// `is_type_go`.
///
/// # Why `UType` has no arm and must not grow one
///
/// `Set` is always legal; there is no `--no-set`.  The two guards are about
/// the *other* two flavours, and the asymmetry is upstream's.
///
/// # Reachability
///
/// Both options are off by default, yet neither error is reachable on an
/// ordinary file, because the scope checker never puts `Prop` or `SSet` in
/// scope without them: `importPrimitives` assembles the implicit
/// `open import Agda.Primitive using (…)` with `Prop` in the using-list only
/// under `isPropEnabled` and `SSet` only under `isTwoLevelEnabled`
/// (`ConcreteToAbstract.hs:1597`, ported at
/// `agda_syntax::translation::concrete_to_abstract::import_primitives`).  A
/// use of a name that is not in scope is `NotInScope`, not this.
///
/// The one way to reach it is the file that writes `open import
/// Agda.Primitive` itself, which brings all of them into scope regardless of
/// the options.  That is why this function had to exist before
/// `agda_cli::pipeline`'s `certifiable_decl` could stop refusing such an
/// import outright, and it is why the whole of its corpus is
/// `~/agda/test/Fail/NeedOptionProp` and `~/agda/test/Fail/NeedOptionTwoLevel`
/// — the two files that do exactly that.
pub(crate) fn univ_checks(tc: &mut Tc<'_>, u: Univ) -> TCM<()> {
    match u {
        Univ::UProp => {
            if tc.st.pragma_options().prop_enabled() {
                Ok(())
            } else {
                type_error(tc, TypeError::NeedOptionProp)
            }
        }
        Univ::UType => Ok(()),
        Univ::USSet => {
            if tc.st.pragma_options().two_level_enabled() {
                Ok(())
            } else {
                type_error(tc, TypeError::NeedOptionTwoLevel)
            }
        }
    }
}

/// `suffixToLevel`: `Set₁` carries its level in the name's suffix.
///
/// # A suffix that does not fit is a **refusal**, not a zero
///
/// Upstream's `Suffix` is an `Integer` and upstream's `Level` is unbounded, so
/// `Set9223372036854775808` is a perfectly ordinary name there — `agda` 2.9.0
/// prints `Set₉₂₂₃₃₇₂₀₃₆₈₅₄₇₇₅₈₀₈` and compares it like any other universe.
/// Here the suffix is an `i64` (truncated from the concrete `u64` in
/// `scope::monad`) and the level is a `u32`, so two narrowings stand between
/// the source text and the sort.
///
/// This used to end `u32::try_from(n).unwrap_or(0)`, and the `0` is the whole
/// bug: `Set9223372036854775808` became `Set`, so `~/agda/test/Fail/Issue5705`
/// — whose entire content is `crash : Set ≡ Set9223372036854775808` and
/// `crash = refl`, and whose golden is `[UnequalTypes]` — **exited 0**.  It
/// was invisible for as long as `Agda.Builtin.Equality` refused to certify at
/// all, and became visible the moment `--cubical-compatible` was honoured;
/// `scripts/sweep-corpora.sh`'s `Fail` exit-0 row found it on the first run
/// afterwards.
///
/// So an out-of-range suffix refuses.  That over-rejects a file naming a
/// universe above `2³²`, which no real development contains and which
/// `test/Fail/Issue5705` only names in order to be rejected anyway.  Widening
/// the representation — `Suffix` to the unbounded integer upstream has, and
/// `Level`'s constant to `u64` — is the real fix, and it is a change to
/// `agda_syntax::scope::monad`'s `CSuffix` conversion and to the level
/// representation, not to this function.
///
/// `rules::application`'s `univ_sort` is the second caller: it had its own copy
/// of the `unwrap_or(0)` and so its own copy of the bug.
pub(crate) fn suffix_to_level(s: a::name::Suffix) -> TCM<u32> {
    match s {
        a::name::Suffix::NoSuffix => Ok(0),
        a::name::Suffix::Suffix(n) => u32::try_from(n).map_err(|_| {
            TCErr::NotImplemented(
                "a universe whose numeric suffix does not fit in 32 bits \
                 (upstream's Suffix is an Integer and its Level is unbounded; \
                 clamping it to Set would make Set == Set<huge>, which is \
                 test/Fail/Issue5705)",
            )
        }),
    }
}

/* -------------------------------------------------------------------------- */
/* Small constructors                                                         */
/* -------------------------------------------------------------------------- */

fn sym(s: &str) -> Symbol {
    agda_utils::intern(s)
}

/// `univSort`: the successor of a sort, unevaluated when it does not compute.
///
/// Upstream is `univSort = fromMaybe (UnivSort s) . univSort'`.  Note that this
/// is **not** [`crate::conversion::sorts::sort_of_sort`], which raises a
/// conversion error on a sort meta because its only caller (`assign`'s
/// `checkSolutionSort`) has already reduced.  `isType'` is applied to a fresh
/// sort meta on almost every call, so it needs the smart constructor.
pub(crate) fn univ_sort(tc: &mut Tc<'_>, s: SortId) -> SortId {
    match crate::conversion::sorts::univ_sort_of(tc, Tier::Scratch, s) {
        Ok(u) => u,
        Err(_) => tc.st.terms.univ_sort_of(Tier::Scratch, s),
    }
}

/// `sort s`: the type `El (univSort s) (Sort s)`.
fn sort_as_type(tc: &mut Tc<'_>, s: SortId) -> TCM<Type> {
    let up = univ_sort(tc, s);
    let term = tc.st.terms.sort_term(Tier::Scratch, s);
    Ok(Type { sort: up, term })
}

/// `newTypeMeta_`: a fresh type with a fresh sort.
pub fn new_type_meta(tc: &mut Tc<'_>) -> TCM<Type> {
    let s = crate::meta_vars::new_sort_meta(tc)?;
    let ty_of = sort_as_type(tc, s)?;
    let (_, v) = crate::meta_vars::new_value_meta(tc, ty_of)?;
    Ok(Type { sort: s, term: v })
}

/// `forceName` in `domFromNamedArgName` (`TypeChecking/Substitute.hs:1476`):
///
/// ```haskell
/// forceName (Named Nothing x) = Named (Just $ WithOrigin Inserted $ Ranged (getRange x) $ nameToArgName x) x
/// forceName x = x
/// ```
pub(crate) fn forced_dom_name(x: &NamedArg<a::Binder>) -> common::NamedName {
    if let Some(n) = &x.thing.name {
        return n.clone();
    }
    let n = x.thing.thing.name.un_bind();
    common::WithOrigin::new(
        common::Origin::Inserted,
        common::Ranged::new(
            agda_syntax::position::HasRange::range(n),
            agda_utils::intern(&n.to_arg_name()),
        ),
    )
}

/// Build a `Dom` for a function domain.
pub(crate) fn mk_dom(tc: &mut Tc<'_>, info: &common::ArgInfo, ty: Type) -> DomId {
    mk_dom_named(tc, info, None, ty)
}

/// [`mk_dom`], carrying upstream's `domName`.
///
/// `domFromNamedArgName` (`TypeChecking/Substitute.hs:1472`) is what puts a
/// name on a `Dom` built from a typed binding, and it is the *only* thing that
/// tells `{_ = A : Set} → A → A` apart from `{A : Set} → A → A`: in the first
/// the argument's *label* is `_` and `A` is merely the bound variable, so
/// `id {A = X}` is `[WrongNamedArgument]`, and in the second the label is `A`
/// and the same application is fine.  Matching named implicits against the
/// `Abs` binder name — which is what this port did, and still does when the
/// `Dom` has no name of its own — cannot see that difference, so it accepted
/// `test/Fail/Issue952-unnamed` and exited 0 on it.
///
/// # Deviation from the Haskell original
///
/// Upstream's `forceName` makes `domName` *always* `Just`, defaulting to the
/// bound name.  The binder sites (Pi and lambda telescopes, module
/// telescopes, record constructor fields) now do the same through
/// [`forced_dom_name`].  The other `Dom` construction sites have no
/// `NamedArg` to take a label from and leave [`NamedNameId::NONE`]; the
/// readers ([`crate::rules::application::dom_label`]) fall back to the
/// binder name there.
///
/// Falling back to the binder is *not* the same as forcing once a binder is
/// renamed: the LHS context names a constructor's `{len : ℕ}` after the
/// pattern variable (`{len = m}` → `m`), and a with-function's telescope is
/// that context.  Upstream's `domName` is still `len` there, so the stripped
/// with-clause pattern `{len = m}` finds its argument; the fallback said
/// `m`, and the clause was `[WrongHidingInLHS]` (`Data.Vec.Bounded.Base`'s
/// `padLeft`).
pub(crate) fn mk_dom_named(
    tc: &mut Tc<'_>,
    info: &common::ArgInfo,
    name: Option<&common::NamedName>,
    ty: Type,
) -> DomId {
    let i = tc.st.terms.intern_arg_info(info.clone());
    let n = tc.st.terms.intern_named_name(name.cloned());
    tc.st.terms.alloc_dom(
        Tier::Scratch,
        Dom {
            info: i,
            name: n,
            is_finite: false,
            tactic: None,
            sort: Some(ty.sort),
            value: ty.term,
        },
    )
}

/// The `Type` a `Dom` stands for.
///
/// A `Dom` in a function domain or in the context always carries its sort; the
/// `None` case is the `Dom' Term Term` form used inside a `PiSort`, which
/// cannot appear here.  It is given a `DummyS` rather than being an
/// `__IMPOSSIBLE__`, so that a bug shows up as a bad error message and not as a
/// panic (no panicking on user-reachable paths).
pub(crate) fn dom_type(tc: &mut Tc<'_>, d: DomId) -> Type {
    let d = *tc.st.terms.dom(d);
    let sort = match d.sort {
        Some(s) => s,
        None => tc.st.terms.dummy_s(Tier::Scratch, sym("domWithoutSort")),
    };
    Type {
        sort,
        term: d.value,
    }
}

/// The sort of a `Dom`, with the same fallback as [`dom_type`].
fn dom_sort(tc: &mut Tc<'_>, d: DomId) -> SortId {
    dom_type(tc, d).sort
}

/// `El (piSort …) (Pi dom cod)`.
fn mk_pi(tc: &mut Tc<'_>, d: DomId, name: Symbol, cod: Type) -> TCM<Type> {
    mk_pi_(tc, d, name, cod, true)
}

/// [`mk_pi`] for `checkLambda`'s `dontUseTargetType`, whose `telePi tel t1`
/// (`Rules/Term.hs:646`) decides `Abs`/`NoAbs` on the type meta `t1` *as
/// is*, not `instantiateFull`ed: `_t1` is applied to the lambda's variable,
/// so the binder stays a named `Abs` even when the body's type turns out not
/// to depend on it.  `λ (z : A) → n` infers `(z : A) → Nat`, as agda prints
/// it (not `A → Nat`).
fn mk_pi_lam(tc: &mut Tc<'_>, d: DomId, name: Symbol, cod: Type) -> TCM<Type> {
    mk_pi_(tc, d, name, cod, false)
}

fn mk_pi_(tc: &mut Tc<'_>, d: DomId, name: Symbol, cod: Type, instantiate: bool) -> TCM<Type> {
    let ds = dom_sort(tc, d);
    // `checkTelePiSort`'s `hasPTSRule a s'` (`Sort.hs:152`), which upstream
    // runs once per telescope entry on the way out of `A.Pi`.  This function
    // *is* that per-entry step — `check_pi_binders` calls it as it unwinds —
    // so the loop is the recursion and the check goes here.  A no-op unless
    // `--level-universe`.
    crate::conversion::sorts::has_pts_rule(tc, d, ds, Abs::abs(name, cod.sort))?;
    let s = match crate::conversion::sorts::pi_sort_of(
        tc,
        Tier::Scratch,
        ds,
        Abs::abs(name, cod.sort),
    ) {
        Ok(s) => s,
        // Not decidable yet: keep the unevaluated `PiSort`, exactly as
        // upstream's `piSort` smart constructor does.
        Err(_) => tc
            .st
            .terms
            .pi_sort(Tier::Scratch, d, ds, Abs::abs(name, cod.sort)),
    };
    // `telePi = telePi' reAbs` (`Substitute.hs:1516`): a binder its codomain
    // does not mention becomes `NoAbs`, with the codomain strengthened out of
    // its scope.  Observable only through printing — `reifyTerm` prints a
    // visible `NoAbs` Pi as `A → B` — which is exactly why it matters:
    // `_fun : (A : Set) → Set` is shown as `Set → Set` by `agda`.
    //
    // Upstream decides on the `instantiateFull`ed body and telescope
    // (`isType_`'s `t0 <- instantiateFull =<< isType_ e`, `tel <-
    // instantiateFull tel`): a sort meta applied to the context mentions every
    // variable until it is solved.  So an apparent occurrence is re-checked on
    // the instantiated codomain — instantiation can only remove occurrences,
    // never add one, so an absent one needs no second look.
    let cod = if instantiate && crate::free::free_in(&mut tc.st.terms, 0, &cod) {
        crate::meta_vars::instantiate_full::instantiate_full_type(tc, cod)?
    } else {
        cod
    };
    let term = if crate::free::free_in(&mut tc.st.terms, 0, &cod) {
        tc.st.terms.pi(Tier::Scratch, d, Abs::abs(name, cod))
    } else {
        let rho = crate::substitute::strengthen_s(&mut tc.st.terms, 1, crate::substitute::id_s());
        let cod = crate::substitute::apply_subst_type(&mut tc.st.terms, Tier::Scratch, rho, cod);
        tc.st.terms.pi(Tier::Scratch, d, Abs::no_abs(name, cod))
    };
    Ok(Type { sort: s, term })
}

/* -------------------------------------------------------------------------- */
/* isType                                                                     */
/* -------------------------------------------------------------------------- */

/// `isType`: check that `e` is a type in the given sort.
pub fn is_type(tc: &mut Tc<'_>, e: &a::Expr, s: SortId) -> TCM<Type> {
    is_type_cmp(tc, Comparison::CmpLeq, e, s)
}

/// `isType'`.
pub fn is_type_cmp(
    tc: &mut Tc<'_>,
    cmp: Comparison,
    e: &a::Expr,
    s: SortId,
) -> TCM<Type> {
    // `traceCall (IsTypeCall c e s)` (`Rules/Term.hs:108`); its `getRange` is
    // `getRange e` (`Monad/Base.hs:4107`), which a meta made inside reads.
    hl_call(tc, e, |tc| with_expr_display_range(tc, e, |tc, cr| tc.trace_call_ranged(Call::IsTypeCall, cr, |tc| {
        let ty = sort_as_type(tc, s)?;
        let v = check_expr_cmp(tc, cmp, e, ty)?;
        Ok(Type { sort: s, term: v })
    })))
}

/// `isType_`: check that `e` is a type and infer its minimal sort.
pub fn is_type_(tc: &mut Tc<'_>, e: &a::Expr) -> TCM<Type> {
    // `traceCall (IsType_ e)` (`Rules/Term.hs:114`), range `getRange e`
    // (`Monad/Base.hs:4108`): `isType_`'s fallback sort meta is made here.
    hl_call(tc, e, |tc| {
        with_expr_display_range(tc, e, |tc, cr| tc.trace_call_ranged(Call::IsTypeCall, cr, |tc| is_type_go(tc, e)))
    })
}

/// [`hl_call`] for a call whose `getRange` is `r`.
#[inline]
pub(crate) fn hl_call_at<R>(
    tc: &mut Tc<'_>,
    r: impl FnOnce() -> agda_syntax::position::Range,
    k: impl FnOnce(&mut Tc<'_>) -> TCM<R>,
) -> TCM<R> {
    crate::interaction::highlighting::highlight_as_type_checked(tc, r, false, k)
}

/// `traceCall c` for a highlighted call `c` whose `getRange` is `getRange e`:
/// its `highlightAsTypeChecked` at the `Interactive` level
/// ([`crate::interaction::highlighting::highlight_as_type_checked`]).
#[inline]
pub(crate) fn hl_call<R>(tc: &mut Tc<'_>, e: &a::Expr, k: impl FnOnce(&mut Tc<'_>) -> TCM<R>) -> TCM<R> {
    crate::interaction::highlighting::highlight_as_type_checked(
        tc,
        || agda_syntax::position::HasRange::range(e),
        false,
        k,
    )
}

/// [`Tc::with_display_range_only`] at `getRange e`, handing `k` the range for
/// its own traced call to carry (one frame on a batch run, not two).
fn with_expr_display_range<R>(
    tc: &mut Tc<'_>,
    e: &a::Expr,
    k: impl FnOnce(&mut Tc<'_>, crate::monad::base::CallRange) -> R,
) -> R {
    let r = agda_syntax::position::HasRange::range(e);
    let cr = crate::monad::base::CallRange::of(r.clone());
    tc.with_display_range_only(&r, |tc| k(tc, cr))
}

/// `fallback = isType' CmpEq e =<< …` on `isType_`'s *own* argument, scope
/// annotations and all: only `case unScope e of` looks through them.  Handing
/// it the unscoped expression lost the `setScope` that `checkExpr'`'s
/// `scopedExpr` makes, so an instance goal in the expression was searched in
/// the enclosing declaration's scope (TypeTopology `Categories.Notation.Pre`:
/// a record field typed under an `open M args` of the record body).
fn is_type_fallback(tc: &mut Tc<'_>, e: &a::Expr) -> TCM<Type> {
    let s = crate::meta_vars::new_sort_meta(tc)?;
    is_type_cmp(tc, Comparison::CmpEq, e, s)
}

fn is_type_go(tc: &mut Tc<'_>, e0: &a::Expr) -> TCM<Type> {
    // `SortKit{ isNameOfUniv } <- sortKit` (`Rules/Term.hs:120`).
    crate::monad::builtin::sort_kit(tc)?;
    let e = scoped_expr(e0);
    match e {
        // `A → B`, non-dependent.
        a::Expr::Fun(f) => {
            // `a <- uncurry (defaultArgDomRew info) <$> checkPiDomain Nothing (info :| []) t`.
            let a = check_domain(tc, &f.domain.info, &f.domain.thing)?;
            let b = is_type_(tc, &f.codomain)?;
            let d = mk_dom(tc, &f.domain.info, a);
            let s = match crate::conversion::sorts::fun_sort_of(
                tc,
                Tier::Scratch,
                a.sort,
                b.sort,
            ) {
                Ok(s) => s,
                Err(_) => tc.st.terms.fun_sort(Tier::Scratch, a.sort, b.sort),
            };
            // `hasPTSRule a (NoAbs underscore $ getSort b)`
            // (`Rules/Term.hs:128`), the `A.Fun` half.  A no-op unless
            // `--level-universe`; `Set → Level` is the shape it catches.
            crate::conversion::sorts::has_pts_rule(
                tc,
                d,
                a.sort,
                Abs::no_abs(sym("_"), b.sort),
            )?;
            let term = tc
                .st
                .terms
                .pi(Tier::Scratch, d, Abs::no_abs(sym("_"), b));
            Ok(Type { sort: s, term })
        }

        // `(Γ) → B`, dependent.
        a::Expr::Pi(p) => {
            let tel: Vec<a::TypedBinding> = p.telescope.clone().into_vec();
            check_pi_telescope_go(tc, &tel, &p.body, Some(e0))
        }

        // `Prop`/`Set`/`SSet` and their ω forms, applied to nothing.
        a::Expr::Def_(d) => {
            if let Some((size, u)) = is_name_of_univ(tc, &d.name)? {
                // `univChecks u`, `Rules/Term.hs:150` — the first thing the
                // arm does, before the suffix is looked at.
                univ_checks(tc, u)?;
                let n = suffix_to_level(d.suffix)?;
                let s = match size {
                    UnivSize::USmall => {
                        let l = tc.st.terms.closed_level(Tier::Scratch, n);
                        tc.st.terms.univ_sort(Tier::Scratch, u, l)
                    }
                    UnivSize::ULarge => tc.st.terms.inf_sort(Tier::Scratch, u, n),
                };
                return sort_of(tc, s);
            }
            is_type_fallback(tc, e0)
        }

        // `Set ℓ`.
        a::Expr::App(app) => {
            let f = scoped_expr(&app.fun);
            if common::visible(&app.arg) {
                if let a::Expr::Def_(d) = f {
                    if d.suffix == a::name::Suffix::NoSuffix {
                        if let Some((UnivSize::USmall, u)) = is_name_of_univ(tc, &d.name)? {
                            // `univChecks u`, `Rules/Term.hs:161`.  Upstream
                            // puts it *ahead* of the
                            // `hasUniversePolymorphism` guard below, and the
                            // order is observable: `Prop 0` under
                            // `--no-prop --no-universe-polymorphism` reports
                            // `[NeedOptionProp]`, not
                            // `[NeedOptionUniversePolymorphism]`.
                            univ_checks(tc, u)?;
                            // ```haskell
                            // unlessM hasUniversePolymorphism $
                            //   typeError NeedOptionUniversePolymorphism
                            // ```
                            //
                            // `Rules/Term.hs:161`, *before* `checkLevel`: the
                            // level argument is never examined, so
                            // `~/agda/test/Fail/NeedOptionUniversePolymorphism`
                            // reports this and not "1 is not a Level" for its
                            // `Type 1`.  Keeping the order matters for the
                            // message a golden compares against, not only for
                            // the verdict.
                            //
                            // The guard is the whole condition and the option
                            // is on by default, so this arm is unreachable
                            // unless the file (or the command line) passed
                            // `--no-universe-polymorphism`.
                            if !tc.st.pragma_options().has_universe_polymorphism() {
                                return type_error(
                                    tc,
                                    TypeError::NeedOptionUniversePolymorphism,
                                );
                            }
                            let l = check_level(tc, &app.arg)?;
                            let s = tc.st.terms.univ_sort(Tier::Scratch, u, l);
                            return sort_of(tc, s);
                        }
                    }
                }
            }
            is_type_fallback(tc, e0)
        }

        // ```haskell
        // A.Generalized s e -> do
        //   (_, t) <- generalizeType (Set1.toSet s) (isType_ e)
        //   return t
        // ```
        //
        // Upstream's commented-out `_ <- return $! t` is a note about forcing,
        // not about behaviour.
        a::Expr::Generalized(g) => {
            let names = crate::rules::decl::generalizable_names(tc, g.names.iter());
            let body = g.body.clone();
            let (_, t) = crate::generalize::generalize_type(tc, &names, move |tc| {
                is_type_(tc, &body)
            })?;
            Ok(t)
        }

        // "Issue #707: Check an existing interaction point".
        a::Expr::QuestionMark(q) => match recheck_question_mark_type(tc, q)? {
            Some(t) => Ok(t),
            None => is_type_fallback(tc, e0),
        },

        _ => is_type_fallback(tc, e0),
    }
}

/// `isType_`'s `A.QuestionMark minfo ii` arm (`Rules/Term.hs:167-205`): a
/// `?` checked as a type a second time (`postulate A B : ?`) reuses its
/// interaction point's meta, applied to the current context's first `n`
/// arguments, at the sort its type yields, instead of making a fresh sort
/// meta.  `None` is `fallback`: no meta yet, or the meta's creation context
/// names are not a prefix of the current ones (`List.isPrefixOf` on
/// `contextNames'`, innermost first, compared by `nameCanonical`).
fn recheck_question_mark_type(tc: &mut Tc<'_>, q: &a::expr::QuestionMark) -> TCM<Option<Type>> {
    if q.id.0 < 0 {
        return Ok(None);
    }
    let ii = crate::monad::state::InteractionId(q.id.0 as u32);
    // `lookupInteractionMeta ii`.
    let Some(x) = tc
        .st
        .interaction_points()
        .find(|(i, _)| *i == ii)
        .and_then(|(_, ip)| ip.meta)
    else {
        return Ok(None);
    };
    let ctx = tc.st.meta(x).info.context;
    // `n = length . envContext . clEnv . miClosRange . mvInfo $ mv`.
    let gamma = tc.st.contexts.entries(ctx);
    let here = tc.intern_context();
    let delta = tc.st.contexts.entries(here);
    let n = gamma.len();
    let dlen = delta.len();
    // `if not (isPrefixOf oldCxtNames newCxtNames) then fallback`.
    if n > dlen || !gamma.iter().zip(delta.iter()).all(|(g, d)| g.name == d.name) {
        return Ok(None);
    }
    // `(vs, rest) <- splitAt' n <$> getContextArgs`: `getContextArgs` is
    // outermost first, `var (dlen-1) … var 0`, each with its entry's
    // `ArgInfo`.
    let vs: Vec<TermId> = (0..n).map(|j| tc.st.terms.var(Tier::Scratch, (dlen - 1 - j) as u32, &[])).collect();
    let es: Vec<crate::syntax_internal::Elim> = (0..n)
        .map(|j| {
            let info = tc.st.terms.dom(delta[dlen - 1 - j].dom).info;
            crate::syntax_internal::Elim::Apply(info, vs[j])
        })
        .collect();
    // `s1 <- reduce =<< piApplyM s0 vs`.
    let s0 = crate::meta_vars::meta_type(tc, x)?;
    let Some(s1) = crate::telescope::pi_apply_m(tc, s0, &vs)? else {
        return crate::monad::base::impossible();
    };
    let s1 = crate::reduce::reduce(tc, s1.term)?;
    // `case unEl s1 of Sort s -> El s (MetaV x vs); _ -> __IMPOSSIBLE__`.
    let Term::Sort(s) = tc.st.terms.view(s1) else {
        return crate::monad::base::impossible();
    };
    let term = tc.st.terms.meta_v(Tier::Scratch, x, &es);
    Ok(Some(Type { sort: s, term }))
}

/// `return . sort`: the `Type` whose term is the sort `s`.
fn sort_of(tc: &mut Tc<'_>, s: SortId) -> TCM<Type> {
    sort_as_type(tc, s)
}

/// `checkLevel`.
fn check_level(tc: &mut Tc<'_>, arg: &NamedArg<a::Expr>) -> TCM<LevelId> {
    // `lvl <- levelType`: `requireLevels`, so an unbound `LEVEL`, `LEVELZERO`,
    // `LEVELSUC` or `LEVELMAX` is `NoBindingForBuiltin` here (issue #6168).
    let lvl = crate::monad::builtin::level_type(tc)?;
    let v = check_named_arg(tc, arg, lvl)?;
    let view = crate::conversion::levels::level_view(tc, v)?;
    Ok(crate::conversion::levels::alloc(
        &mut tc.st.terms,
        Tier::Scratch,
        &view,
    ))
}

/// `isTypeEqualTo`.
pub fn is_type_equal_to(tc: &mut Tc<'_>, e0: &a::Expr, t: Type) -> TCM<Type> {
    match scoped_expr_set(tc, e0) {
        // An omitted domain type: nothing to check.
        a::Expr::Underscore(i) if i.number.is_none() => Ok(t),
        e => {
            let t2 = is_type(tc, e, t.sort)?;
            crate::conversion::leq_type(tc, t, t2)?;
            Ok(t2)
        }
    }
}

/* -------------------------------------------------------------------------- */
/* Telescopes                                                                 */
/* -------------------------------------------------------------------------- */

/// `checkPiTelescope tel $ \tel -> telePi tel <$> isType_ body`, fused.
///
/// Fused because the telescope is only ever used to rebuild the `Pi`, and
/// building it separately would mean an `unflattenTel` that this does not need.
pub fn check_pi_telescope(
    tc: &mut Tc<'_>,
    tel: &[a::TypedBinding],
    body: &a::Expr,
) -> TCM<Type> {
    check_pi_telescope_go(tc, tel, body, None)
}

/// [`check_pi_telescope`]; `inst` is `isType_`'s `A.Pi` arm
/// (`Rules/Term.hs:131-136`), which `instantiateFull`s both halves:
///
/// ```haskell
/// A.Pi _ tel e -> do
///   (t0, t') <- checkPiTelescope (List1.toList tel) $ \ tel -> do
///     t0  <- instantiateFull =<< isType_ e
///     tel <- instantiateFull tel
///     checkTelePiSort tel (getSort t0)
///     return (t0, telePi tel t0)
/// ```
///
/// `instantiateFull` there includes `etaOnce` (`Reduce.hs:1629`), and that is
/// observable: the type is eta-short before any clause is checked against it,
/// so `X (λ z → x (fst z , snd z)) == x` is stored as `X x == x` and `X x =?=
/// x` is a Miller pattern (`Succeed/EtaContractToMillerPattern`).  The other
/// callers (`checkAxiom`'s generalised telescope, `abstract ptel t`) do not
/// `instantiateFull`, so they pass `false`.
fn check_pi_telescope_go(
    tc: &mut Tc<'_>,
    tel: &[a::TypedBinding],
    body: &a::Expr,
    inst: Option<&a::Expr>,
) -> TCM<Type> {
    let Some((b, rest)) = tel.split_first() else {
        let t0 = is_type_(tc, body)?;
        return if inst.is_some() {
            crate::meta_vars::instantiate_full::instantiate_full_eta_type(tc, t0)
        } else {
            Ok(t0)
        };
    };
    match b {
        a::TypedBinding::TLet(l) => {
            let bs: Vec<a::LetBinding> = l.bindings.clone().into_vec();
            check_let_bindings(tc, &bs, |tc| check_pi_telescope_go(tc, rest, body, inst))
        }
        a::TypedBinding::TBind(tb) => {
            // `tac <- traverse (checkTacticAttribute lamOrPi) $
            // theTacticAttribute $ tbTacticAttr tac` (`Rules/Term.hs:391`),
            // before the domain, in the context outside the binding.
            let tac = match tb.info.tactic.the_tactic_attribute() {
                None => None,
                Some(r) => Some(check_tactic_attribute(tc, &r.thing)?),
            };
            let names: Vec<NamedArg<a::Binder>> = tb.names.clone().into_vec();
            check_pi_binders(tc, &names, &tb.ty, tac, rest, body, inst)
        }
    }
}

/// `checkDomain PiNotLam` (`Rules/Term.hs:314`), the modality part:
///
/// ```haskell
/// t <- applyQuantityToJudgement q $
///      applyCohesionToContext c $
///      applyWhenM (optPolarity …) (applyPolarityToContext negativePolarity) $
///      modEnv lamOrPi $ isType_ e
/// ```
///
/// `modEnv PiNotLam = id` — a Pi domain is *not* `workOnTypes`'d, a lambda's
/// ascribed domain is (see `check_lambda_binders`).  The `--polarity` branch is
/// omitted: the pragma options are not threaded into `TCState` in this wave, so
/// the conservative choice is not to divide, which can only over-reject and
/// never over-accept.
pub(crate) fn check_domain(
    tc: &mut Tc<'_>,
    info: &common::ArgInfo,
    e: &a::Expr,
) -> TCM<Type> {
    check_domain_(tc, info, e, false)
}

/// `checkDomain (LamNotPi _)`: as [`check_domain`], with `modEnv (LamNotPi
/// _) = workOnTypes` (`Rules/Term.hs:375`) around `isType_`.  This is the
/// mode of `checkTelescope` (`:282`), i.e. of module, data and record
/// telescopes.
pub(crate) fn check_domain_lam(
    tc: &mut Tc<'_>,
    info: &common::ArgInfo,
    e: &a::Expr,
) -> TCM<Type> {
    check_domain_(tc, info, e, true)
}

fn check_domain_(
    tc: &mut Tc<'_>,
    info: &common::ArgInfo,
    e: &a::Expr,
    lam_not_pi: bool,
) -> TCM<Type> {
    // `checkAllIrrelevanceAllowed xs` (`Rules/Term.hs:328`), which sits inside
    // `checkDomain` upstream too.  A no-op unless `--no-irrelevance`.
    crate::rules::modality::check_arg_irrelevance_allowed(tc, info)?;
    let q = info.modality.quantity.clone();
    let c = info.modality.cohesion;
    let t = crate::rules::modality::apply_quantity_to_judgement(tc, &q, |tc| {
        crate::rules::modality::apply_cohesion_to_context(tc, c, |tc| {
            if lam_not_pi {
                crate::rules::modality::work_on_types(tc, |tc| is_type_(tc, e))
            } else {
                is_type_(tc, e)
            }
        })
    })?;
    // ```haskell
    // when (any (\x -> case getLock x of { IsLock{} -> True ; _ -> False }) xs) $ do
    //   unlessM (isJust <$> getName' builtinLockUniv) $ do
    //     typeError $ NoBindingForPrimitive builtinLockUniv
    //   equalSort (getSort t) LockUniv
    // ```
    //
    // (`Rules/Term.hs:338-343`).  Every name of a binding shares one `info`
    // here (see `check_pi_binders`), so `any` over `xs` is this one test.
    if matches!(
        common::LensLock::get_lock(&info.annotation.lock),
        common::Lock::IsLock(_)
    ) {
        use agda_syntax::builtin::PrimitiveId;
        if crate::monad::builtin::get_primitive_name(&*tc, PrimitiveId::PrimLockUniv).is_none() {
            return type_error(tc, TypeError::NoBindingForPrimitive(PrimitiveId::PrimLockUniv));
        }
        let lock_univ = tc
            .st
            .terms
            .nullary_sort(Tier::Scratch, crate::syntax_internal::NodeTag::LockUniv);
        crate::conversion::equal_sort(tc, t.sort, lock_univ)?;
    }
    Ok(t)
}

fn check_pi_binders(
    tc: &mut Tc<'_>,
    names: &[NamedArg<a::Binder>],
    ty: &a::Expr,
    tac: Option<TermId>,
    rest: &[a::TypedBinding],
    body: &a::Expr,
    inst: Option<&a::Expr>,
) -> TCM<Type> {
    let Some(x) = names.first() else {
        return check_pi_telescope_go(tc, rest, body, inst);
    };
    // `(rew, t) <- checkDomain lamOrPi (Just x) xps e` (`Rules/Term.hs:401`):
    // the domain is checked **once** for the whole binding, and
    // `namedBindsToTel1 xs t` gives every name that one type.
    //
    // This used to re-check the domain per name, which is not the same thing
    // when the domain has a hole: `(x y : _) → P x → Q y → A` gave `x` and
    // `y` two independent type metas, so it was ACCEPTED with `x : A`,
    // `y : B`, where agda 2.9.0 makes them share one type and rejects it
    // (postpass-oracle `RejPiMultiBinderSharesType`; present at the branch
    // point).  `checkAllIrrelevanceAllowed xs` is over every name.
    for y in &names[1..] {
        crate::rules::modality::check_arg_irrelevance_allowed(tc, &y.info)?;
    }
    let a = check_domain(tc, &x.info, ty)?;
    // `Rules/Term.hs:405-416` (#3534): an instance binder whose type has no
    // output type name, or a visible argument left, gets the warning
    // `InstanceNoOutputTypeName` / `InstanceArgWithExplicitArg`:
    //
    // ```haskell
    // List1.unlessNull (List1.filter isInstance xps) $ \ ixs -> do
    //   (tel, _, target) <- getOutputTypeName t
    //   case target of
    //     …
    //     OutputTypeVisiblePi{} -> setCurrentRange e $
    //       warning . InstanceArgWithExplicitArg =<< prettyTCM (A.mkTBind r ixs e)
    //     NoOutputTypeName -> setCurrentRange e $
    //       warning . InstanceNoOutputTypeName =<< prettyTCM (A.mkTBind r ixs e)
    // ```
    //
    // An interaction load shows them in its goal buffer (`test/interaction/
    // Issue2347`'s `*All Goals, Warnings*`), which this port does not
    // compute there, so a run with the display table still refuses.
    let ixs: Vec<NamedArg<a::Binder>> = names
        .iter()
        .filter(|y| matches!(y.info.hiding, agda_syntax::common::Hiding::Instance(_)))
        .cloned()
        .collect();
    if let Some(ixs) = agda_utils::List1::from_vec(ixs) {
        let (_, target) = crate::instance_arguments::get_output_type_name(tc, a)?;
        let visible_pi = match target {
            crate::instance_arguments::OutputTypeName::None_ => Some(false),
            crate::instance_arguments::OutputTypeName::VisiblePi => Some(true),
            _ => None,
        };
        if let Some(visible_pi) = visible_pi {
            if tc.st.display.as_deref().is_some_and(|d| !d.batch) {
                return Err(TCErr::NotImplemented(
                    "the warning on an instance argument with no output type name \
                     (InstanceNoOutputTypeName / InstanceArgWithExplicitArg) in an interaction load",
                ));
            }
            let tb = a::TypedBinding::TBind(Box::new(a::binding::TBind {
                range: agda_syntax::position::Range::None,
                info: a::TypedBindingInfo::default(),
                names: ixs,
                ty: ty.clone(),
            }));
            crate::warning_pretty::instance_binder_warning(tc, visible_pi, &tb, inst);
        }
    }
    check_pi_binders_at(tc, names, names, a, tac, rest, body, inst)
}

/// `checkTacticAttribute PiNotLam (Ranged r e)` (`Rules/Term.hs:462`):
///
/// ```haskell
/// expectedType <- el primAgdaTerm --> el (primAgdaTCM <#> primLevelZero <@> primUnit)
/// checkExpr e expectedType
/// ```
///
/// The `LamNotPi ModTelData` arm (`TacticAttributeNotAllowed`) is the
/// module-telescope binder rules' business; [`check_pi_telescope`] is only
/// reached for a `Pi`.
pub(crate) fn check_tactic_attribute(tc: &mut Tc<'_>, e: &a::Expr) -> TCM<TermId> {
    let ty = crate::reflection::eval::term_to_tc_unit(tc)?;
    check_expr(tc, e, ty)
}

/// The per-name half of [`check_pi_binders`]: bind each name at the one
/// checked domain `a`, raised past the names already bound.
///
/// `group` is the whole binding (`xps`).  Once every name of it is in the
/// context, its pattern binders are bound as `let`s of their variables before
/// the rest of the telescope is checked:
///
/// ```haskell
/// addContext (xs', t) $ addTypedPatterns xps (ret tel)
/// ```
///
/// (`Rules/Term.hs`, `checkTypedBindings`), so `((a , b) : Σ A B) → C a b` is
/// `(x : Σ A B) → let (a , b) = x in C a b`, checked by
/// [`add_typed_patterns`] as the lambda case already is.
fn check_pi_binders_at(
    tc: &mut Tc<'_>,
    group: &[NamedArg<a::Binder>],
    names: &[NamedArg<a::Binder>],
    a: Type,
    tac: Option<TermId>,
    rest: &[a::TypedBinding],
    body: &a::Expr,
    inst: Option<&a::Expr>,
) -> TCM<Type> {
    let Some((x, more)) = names.split_first() else {
        let xps: Vec<&NamedArg<a::Binder>> = group.iter().collect();
        return add_typed_patterns(tc, &xps, |tc| check_pi_telescope_go(tc, rest, body, inst));
    };
    // `namedBindsToTel1 xs t` builds each entry with `domFromNamedArgName`, so
    // the label the user wrote in `{lbl = x : A}` reaches the `Dom`.
    let d = mk_dom_named(tc, &x.info, Some(&forced_dom_name(x)), a);
    // `setTacRewTel tac rew`: `dom & dTactic .~ tac`, the tactic raised past
    // the names already bound (`setTacRewTel (raise 1 tac) …`).
    let d = match tac {
        None => d,
        Some(t) => {
            let dm = Dom { tactic: Some(t), ..*tc.st.terms.dom(d) };
            tc.st.terms.alloc_dom(Tier::Scratch, dm)
        }
    };
    let n = x.thing.thing.name.un_bind();
    let s = sym(&n.to_arg_name());
    let cod = add_context_var(
        tc,
        Some(n.id),
        CxEntry { name: s, dom: d },
        |tc| {
            let rho = crate::substitute::raise_s(&mut tc.st.terms, 1);
            let a1 = crate::substitute::apply_subst_type(&mut tc.st.terms, Tier::Scratch, rho, a);
            let tac1 = tac.map(|t| {
                crate::substitute::apply_subst_term(&mut tc.st.terms, Tier::Scratch, rho, t)
            });
            check_pi_binders_at(tc, group, more, a1, tac1, rest, body, inst)
        },
    )?;
    // `tel <- instantiateFull tel` (`Rules/Term.hs:134`), after the body: see
    // [`check_pi_telescope_go`].
    let d = if inst.is_some() {
        crate::meta_vars::instantiate_full::instantiate_full_eta_dom(tc, d)?
    } else {
        d
    };
    mk_pi(tc, d, s, cod)
}

/* -------------------------------------------------------------------------- */
/* Let bindings                                                               */
/* -------------------------------------------------------------------------- */

/// `checkLetBindings`.
pub fn check_let_bindings<R>(
    tc: &mut Tc<'_>,
    bs: &[a::LetBinding],
    k: impl FnOnce(&mut Tc<'_>) -> TCM<R>,
) -> TCM<R> {
    let Some((b, rest)) = bs.split_first() else {
        return k(tc);
    };
    check_let_binding(tc, b, |tc| check_let_bindings(tc, rest, k))
}

/// `checkLetBinding'`.
fn check_let_binding<R>(
    tc: &mut Tc<'_>,
    b: &a::LetBinding,
    k: impl FnOnce(&mut Tc<'_>) -> TCM<R>,
) -> TCM<R> {
    // `traceCallCPS' (CheckLetBinding b)` (`Rules/Term.hs:2115`): the
    // continuation runs under it here, which only makes error rendering
    // refuse more.
    //
    // `envRange`: the binding's range (`getRange (CheckLetBinding b) =
    // getRange b`); the continuation gets the entry range back, as
    // `traceCallCPS'` restores it.
    let outer = tc.closure_range();
    let r = crate::monad::base::CallRange::of(agda_syntax::position::HasRange::range(b));
    // Highlighted at the `Interactive` level: printed before the binding and
    // after the continuation, which runs under the `envHighlightingRange`
    // from before the call.
    let hl = crate::interaction::highlighting::hl_pre(tc, || agda_syntax::position::HasRange::range(b));
    let hl_outer = crate::interaction::highlighting::hl_outer_range(&hl);
    let res = crate::interaction::highlighting::hl_with_range(tc, &hl, |tc| {
        crate::error_pretty::opaque_call_ranged(tc, "CheckLetBinding", r, |tc| {
            check_let_binding_(tc, b, move |tc| {
                tc.scoped(
                    |e| {
                        if let Some(o) = hl_outer {
                            std::rc::Rc::make_mut(&mut e.cold).highlighting_range = o;
                        }
                    },
                    |tc| tc.trace_range(crate::monad::base::CallRange::Base(outer), k),
                )
            })
        })
    });
    if res.is_ok() {
        crate::interaction::highlighting::hl_post(tc, &hl);
    }
    res
}

fn check_let_binding_<R>(
    tc: &mut Tc<'_>,
    b: &a::LetBinding,
    k: impl FnOnce(&mut Tc<'_>) -> TCM<R>,
) -> TCM<R> {
    match b {
        a::LetBinding::LetBind(lb) => {
            // `checkIrrelevanceAllowed info` (`Rules/Term.hs:1996`).
            crate::rules::modality::check_arg_irrelevance_allowed(tc, &lb.arg_info)?;
            // `checkLetBinding'`: the type is a type (`workOnTypes`), and the
            // body is checked in the binding's own modal position
            // (`applyModalityToContext info`).
            let t = crate::rules::modality::work_on_types(tc, |tc| is_type_(tc, &lb.ty))?;
            let m = lb.arg_info.modality.clone();
            // "#4131: Only DontExpandLast if no user written type signature":
            // `check | getOrigin info == Inserted = checkDontExpandLast
            //        | otherwise = checkExpr'`.
            let dont_expand = lb.arg_info.origin == common::Origin::Inserted;
            let v = crate::rules::modality::apply_modality_to_context(tc, &m, |tc| {
                if dont_expand {
                    check_dont_expand_last(tc, Comparison::CmpLeq, &lb.body, t)
                } else {
                    check_expr_cmp(tc, Comparison::CmpLeq, &lb.body, t)
                }
            })?;
            // `addLetBinding info …`: the `ArgInfo` carries `instance`.
            let inst = matches!(lb.arg_info.hiding, common::Hiding::Instance(_));
            add_let_binding(tc, lb.name.un_bind().id, v, t, m, inst, k)
        }
        // ```haskell
        // checkLetBinding' b@(A.LetAxiom i info x t) ret = do
        //   t <- workOnTypes $ isType_ t
        //   current <- currentModule
        //   checkIrrelevanceAllowed info
        //   -- Note: if addConstant is called under a nontrivial context then
        //   -- it'll automatically quantify the type we give it over the context
        //   axn <- qualify current <$> freshName_ (A.unBind x)
        //   addConstant' axn info t defaultAxiom
        //   val <- Def axn . fmap Apply <$> getContextArgs
        //   addLetAxiom info UserWritten (A.unBind x) val t ret
        // ```
        // (`Rules/Term.hs:2003-2015`).
        a::LetBinding::LetAxiom(lb) => {
            let t = crate::rules::modality::work_on_types(tc, |tc| is_type_(tc, &lb.ty))?;
            crate::rules::modality::check_arg_irrelevance_allowed(tc, &lb.arg_info)?;
            let Some(current) = tc.env.cold.current_module else {
                return Err(TCErr::NotImplemented("a let axiom outside a module"));
            };
            let n = tc.st.fresh_name_like(lb.name.un_bind());
            let axn = a::name::QName {
                module_name: tc.st.side.module(current).clone(),
                name: n,
            };
            crate::rules::decl::add_let_axiom(tc, &axn, t, lb.arg_info.modality.clone())?;
            let qid = tc.st.terms.intern_qname(axn);
            let v = {
                let tel = tc.context_telescope();
                let args = crate::telescope::tele_args(&mut tc.st.terms, Tier::Scratch, &tel);
                tc.st.terms.def(Tier::Scratch, qid, &args)
            };
            // `addLetAxiom info …`: as above, an `instance` axiom is a
            // candidate.
            let inst = matches!(lb.arg_info.hiding, common::Hiding::Instance(_));
            add_let_binding(tc, lb.name.un_bind().id, v, t, lb.arg_info.modality.clone(), inst, k)
        }
        // Only for highlighting; upstream's `checkLetBinding' A.LetOpen{} ret = ret`.
        a::LetBinding::LetOpen(_) => k(tc),
        a::LetBinding::LetPatBind(lb) => check_let_pat_bind(tc, lb, k),
        // ```haskell
        // checkLetBinding' (A.LetApply i erased x modapp copyInfo dir) ret = do
        //   -- Any variables in the context that doesn't belong to the current
        //   -- module should go with the new module.
        //   fv   <- getCurrentModuleFreeVars
        //   n    <- getContextSize
        //   let new = n - fv
        //   checkSectionApplication i erased x modapp copyInfo dir{ publicOpen = Nothing }
        //   withAnonymousModule x new ret
        // ```
        // (`Rules/Term.hs:2086`.)  The copies are abstracted over the *whole*
        // context, so a use of one inside `ret` has to be applied to the
        // `new` variables the current module's section does not account for;
        // `withAnonymousModule` is what makes `moduleParamsToApply x` count
        // them (see `rules::decl::get_anonymous_variables`).
        //
        // `checkImportDirective` and the `publicOpen = Nothing` rewrite are
        // scope-level; `setRunTimeModeUnlessInHardCompileTimeMode` is
        // `--erasure`, which is out of scope.
        a::LetBinding::LetApply(la) => {
            // `getCurrentModuleFreeVars = size <$> (lookupSection =<< currentModule)`.
            let fv = match tc.env.cold.current_module {
                Some(m) => tc.st.section_size(m),
                None => 0,
            };
            let n = tc.env.context.len() as usize;
            let Some(new) = n.checked_sub(fv) else {
                // The context is shorter than the current module's section:
                // we are not inside that module's telescope at all, which
                // upstream's subtraction does not anticipate either.
                return crate::monad::base::impossible();
            };
            // `traceCall (CheckSectionApplication (getRange i) …)`.
            let r = crate::monad::base::CallRange::of(agda_syntax::position::HasRange::range(&la.info));
            crate::error_pretty::opaque_call_ranged(tc, "CheckSectionApplication", r, |tc| {
                crate::rules::decl::check_section_application(
                    tc,
                    &la.erased,
                    &la.name,
                    &la.application,
                    &la.copy_info,
                )
            })?;
            let x = tc.st.side.intern_module(la.name.clone());
            let anon = tc.st.side.anon_cons(tc.env.cold.anonymous_modules, x, new);
            tc.scoped(
                |env| {
                    let cold = std::rc::Rc::make_mut(&mut env.cold);
                    cold.anonymous_modules = anon;
                },
                k,
            )
        }
    }
}

/// The `A.LetPatBind` arm of `checkLetBinding'` (`Rules/Term.hs:2017-2084`):
/// `let p = e in …`, an irrefutable pattern of record constructors.
///
/// ```haskell
/// checkLetBinding' b@(A.LetPatBind i ai p e) ret = do
///     p <- expandPatternSynonyms p
///     checkIrrelevanceAllowed ai
///     (v, t) <- applyModalityToContext ai $ inferExpr' ExpandLast e
///     let t0 = El (getSort t) $ Pi (defaultArgDom ai t) (NoAbs underscore __DUMMY_TYPE__)
///         p0 = Arg ai (Named Nothing p)
///     fvs <- getContextSize
///     checkLeftHandSide (CheckPattern p EmptyTel t) noRange LetLHS [p0] t0 NoWithFunction [] $
///       \ (LHSResult _ delta0 ps _ _t _ asb _ _) -> bindAsPatterns asb $ do
///         let p = case drop fvs ps of [p] -> namedArg p; _ -> __IMPOSSIBLE__
///             delta = telFromList $ drop fvs $ telToList delta0
///         fs <- recordPatternToProjections p
///         cxt0 <- getContext
///         let binds  = cxTake (size delta) cxt0
///             sigma = map' ($ v) fs
///             sub    = parallelS (reverse sigma)
///         updateContext sub (cxDrop toDrop) $ do
///           let tsl  = applySubst sub (flattenTel delta)
///           …
///           foldr (uncurry4 $ flip addLetBinding UserWritten) ret $ List.zip4 infos xs sigma ts
/// ```
///
/// What makes it sound is the `LetLHS` argument: [`lhs::check_left_hand_side_mf`]
/// refuses every pattern that is not a record constructor (a literal, a face
/// constraint, any `data` constructor however many constructors its type has)
/// with `ShouldBeRecordPattern`, and the record arm keeps
/// `checkMatchingAllowed`'s coinductive and no-eta guards.  So the pattern
/// cannot fail to match, and binding each variable to a chain of projections
/// out of `v` is exactly what matching would have bound.
///
/// # Deviations
///
/// * The continuation runs in Γ.Δ upstream, and `updateContext sub (cxDrop
///   …)` then *removes* Δ again.  Here the left-hand-side check returns its
///   result to Γ instead, and the let-bindings are added there.  Same context,
///   same bindings, without a context-rewriting primitive this port lacks.
/// * `bindAsPatterns asb`: the as-bindings live in Γ.Δ; the same `sub` is
///   applied to them to bring them to Γ.
fn check_let_pat_bind<R>(
    tc: &mut Tc<'_>,
    lb: &a::binding::LetPatBind,
    k: impl FnOnce(&mut Tc<'_>) -> TCM<R>,
) -> TCM<R> {
    use crate::syntax_internal::{Elim, Pattern};
    // `p <- expandPatternSynonyms p`.
    let p0: NamedArg<a::Pattern> = agda_syntax::common::Arg {
        info: lb.arg_info.clone(),
        thing: agda_syntax::common::Named { name: None, thing: lb.pattern.clone() },
    };
    let p0 = crate::rules::expand_pattern_synonyms(tc, vec![p0])?;
    // `checkIrrelevanceAllowed ai`.
    crate::rules::modality::check_arg_irrelevance_allowed(tc, &lb.arg_info)?;
    // `(v, t) <- applyModalityToContext ai $ inferExpr' ExpandLast e`.
    let m = lb.arg_info.modality.clone();
    let (v, t) = crate::rules::modality::apply_modality_to_context(tc, &m, |tc| {
        infer_expr_exh(tc, crate::rules::ExpandHidden::ExpandLast, &lb.body)
    })?;
    let v = tc.st.terms.promote(v).get();
    // `t0 = El (getSort t) $ Pi (defaultArgDom ai t) (NoAbs underscore __DUMMY_TYPE__)`.
    let t0 = {
        let d = mk_dom(tc, &lb.arg_info, t);
        let ds = tc.st.terms.dummy_s(Tier::Scratch, sym("let-pattern"));
        let dt = tc.st.terms.dummy(Tier::Scratch, sym("let-pattern"), &[]);
        let cod = Type { sort: ds, term: dt };
        let pi = tc.st.terms.pi(Tier::Scratch, d, Abs::no_abs(sym("_"), cod));
        Type { sort: t.sort, term: pi }
    };
    // The LHS check, returning what the continuation needs to Γ (see the
    // deviation note).
    // `CheckPattern p EmptyTel t`: the expanded pattern's range.
    let call_range = crate::monad::base::CallRange::of(agda_syntax::position::HasRange::range(&p0[0].thing.thing));
    let ((tel, pat, names, asb), hl) = crate::rules::lhs::check_left_hand_side_mf_deferred(
        tc,
        call_range,
        crate::rules::lhs::LetOrClause::LetLHS,
        &p0,
        t0,
        None,
        |_tc, r| {
            // "After dropping the free variable patterns there should be a
            //  single pattern left."  This port leaves Γ ambient, so there are
            // none to drop.
            let [p] = r.pats.as_slice() else {
                return crate::monad::base::impossible();
            };
            // `bindAsPatterns asb` (`Rules/Term.hs:2032`): the as-bindings
            // live in Γ.Δ and are carried out to Γ below, by the same `sub`.
            Ok((
                r.tel.clone(),
                p.thing.thing.clone(),
                r.var_names.clone(),
                r.as_bindings.clone(),
            ))
        },
    )?;
    let n = tel.len();

    // `fs <- recordPatternToProjections p` (`RecordPatterns.hs:64`), applied
    // to `v` at once (`sigma = map' ($ v) fs`), and filed by the de Bruijn
    // index of the variable each projection chain ends in.  A worklist, since
    // the pattern is user-sized.
    let mut sigma: Vec<Option<TermId>> = vec![None; n];
    let mut work: Vec<(Pattern<crate::syntax_internal::DBPatVar>, TermId)> = vec![(pat, v)];
    while let Some((q, u)) = work.pop() {
        match q {
            Pattern::VarP(_, x) => {
                let i = x.index as usize;
                let Some(slot) = i.checked_add(1).and_then(|j| n.checked_sub(j)) else {
                    return crate::monad::base::impossible();
                };
                if sigma[slot].replace(u).is_some() {
                    return crate::monad::base::impossible();
                }
            }
            Pattern::ConP(c, _ci, ps) => {
                // "Invariant: this function is only invoked on record
                //  patterns."  Upstream reads the record off `conPType`; the
                // constructor's own `conData` is the same name.
                let cname = tc.st.terms.con_head(c).name;
                let rec = tc
                    .st
                    .def_id(cname)
                    .and_then(|i| tc.st.definition(i))
                    .and_then(|d| match &d.the_def {
                        Defn::Constructor(cd) => Some(cd.data_name),
                        _ => None,
                    });
                let Some(rec) = rec else {
                    return crate::monad::base::impossible();
                };
                let Some(Defn::Record(rd)) = tc
                    .st
                    .def_id(rec)
                    .and_then(|i| tc.st.definition(i))
                    .map(|d| d.the_def.clone())
                else {
                    // `__IMPOSSIBLE_VERBOSE__ "ConP can only belong to a
                    // record type"`: `LetLHS` refused every data constructor.
                    return crate::monad::base::impossible();
                };
                // `unless (YesEta == recEtaEquality rt) $ warning
                // ShouldBeEtaRecordPattern` (`RecordPatterns.hs:90-91`), and
                // the pattern is translated all the same.  Only a record
                // declared `pattern` gets here without eta: `LetLHS` has
                // already refused any other with `SplitOnNonEtaRecord`
                // (`checkMatchingAllowed`, `Rules/LHS.hs:1632`).  The text is
                // `prettyWarning`'s (`Pretty/Warning.hs:764`).
                let eta = match rd.eta_equality {
                    crate::monad::state::EtaEquality::Specified(b)
                    | crate::monad::state::EtaEquality::Inferred(b) => b,
                };
                if !eta {
                    let range = tc.env.cold.range;
                    tc.st.warn(crate::monad::state::TCWarning {
                        deferred: false,
                        terms: crate::monad::state::PrintedTerms::No,
                        context: None,
                        name: "ShouldBeEtaRecordPattern",
                        range,
                        message: "Irrefutable matching on non-eta record constructor".into(),
                    });
                }
                if rd.fields.len() != ps.len() {
                    return crate::monad::base::impossible();
                }
                // `zipWithM comb (map proj fields) (map namedArg ps)`,
                // `proj p = (`applyE` [Proj ProjSystem $ unDom p])`.
                for (f, sp) in rd.fields.iter().zip(ps.into_vec()) {
                    let e = Elim::Proj(agda_syntax::common::ProjOrigin::ProjSystem, f.thing);
                    let uf = crate::substitute::apply_elims(&mut tc.st.terms, Tier::Scratch, u, &[e]);
                    work.push((sp.thing.thing, uf));
                }
            }
            // `LitP`, `DotP`, `IApplyP`, `DefP`, `ProjP`: "ruled out by
            // checkValidLetPattern" upstream.
            _ => {
                return Err(TCErr::NotImplemented(
                    "a let-bound pattern that is not built from variables and \
                     record constructors (recordPatternToProjections)",
                ))
            }
        }
    }
    let sigma: Vec<TermId> = match sigma.into_iter().collect::<Option<Vec<_>>>() {
        Some(s) => s,
        None => return crate::monad::base::impossible(),
    };

    // `ts = applySubst sub (flattenTel delta)` with `sub = parallelS (reverse
    // sigma)`: entry `j` lives under Γ and the first `j` entries of Δ, which
    // `parallelS` of those `j` values (innermost first) takes back to Γ.
    let mut vs = tc.env.vars.clone();
    // `bindAsPatterns asb $ do … updateContext sub (cxDrop toDrop) $ …`
    // (`Rules/LHS.hs:586`, `Rules/Term.hs:2032-2066`): each `x@p` is a let
    // binding `x = v : a` made in Γ.Δ, and `updateContext sub` carries it to
    // Γ (its `Open` value is read through the new checkpoint's `sub`).  Here
    // the substitution is applied to the binding directly, and the binding is
    // made outermost, before the pattern variables, as `bindAsPatterns` wraps
    // their `foldr`.
    if !asb.is_empty() {
        let mut us: Vec<TermId> = sigma.clone();
        us.reverse();
        let rho = crate::substitute::parallel_s(&mut tc.st.terms, &us);
        for b in &asb {
            let term = crate::substitute::apply_subst_term(&mut tc.st.terms, Tier::Scratch, rho, b.term);
            let ty = crate::substitute::apply_subst_type(&mut tc.st.terms, Tier::Scratch, rho, b.ty);
            let value = tc.st.terms.promote(term);
            let ty = tc.st.terms.promote_ty(ty);
            vs = Some(crate::rules::VarStack::push(
                &vs,
                crate::rules::VarEntry::Let {
                    name: b.name.id,
                    value,
                    ty,
                    modality: b.modality.clone(),
                    // As `lhs::bind_as_patterns` (#7819).
                    instance: b.instance.then_some(tc.env.current_checkpoint),
                    open_at: None,
                    inserted: true,
                },
            ));
        }
    }
    for (j, e) in tel.entries.iter().enumerate() {
        let dom_ty = dom_type(tc, e.dom);
        let mut us: Vec<TermId> = sigma[..j].to_vec();
        us.reverse();
        let rho = crate::substitute::parallel_s(&mut tc.st.terms, &us);
        let ty = crate::substitute::apply_subst_type(&mut tc.st.terms, Tier::Scratch, rho, dom_ty);
        let (modality, is_inst) = {
            let info = tc.st.terms.dom(e.dom).info;
            let ai = tc.st.terms.arg_info(info);
            (ai.modality.clone(), matches!(ai.hiding, agda_syntax::common::Hiding::Instance(_)))
        };
        // `addLetBinding info UserWritten x v t`, for *every* entry of Δ
        // (`xs = map ctxEntryName (reverse binds)`).  A slot with no user name
        // cannot be referred to by name, but an *instance* slot is still an
        // instance candidate: `λ (hasNonTrivialDivisor d<n d∣n) → …` binds
        // the record's `.{{nontrivial}}` field, and instance search finds it
        // (stdlib `Data.Nat.Primality`'s `prime?`, [InstanceNoCandidate]).
        // Other unnamed slots are still skipped: nothing can observe them.
        let name = match names.get(j) {
            Some(Some(x)) => x.id,
            _ if is_inst => tc.st.fresh_name_id(),
            _ => continue,
        };
        let value = tc.st.terms.promote(sigma[j]);
        let ty = tc.st.terms.promote_ty(ty);
        vs = Some(crate::rules::VarStack::push(
            &vs,
            crate::rules::VarEntry::Let {
                name,
                value,
                ty,
                modality,
                // `isInstance info` (see `add_let_binding`).
                instance: is_inst.then_some(tc.env.current_checkpoint),
                open_at: None,
                inserted: false,
            },
        ));
    }
    // `traceCallCPS (CheckPattern p …)`'s closing `Interactive` print comes
    // after the continuation.
    let res = tc.scoped(|e| e.vars = vs, k)?;
    crate::interaction::highlighting::hl_post(tc, &hl);
    Ok(res)
}

/* -------------------------------------------------------------------------- */
/* record where                                                               */
/* -------------------------------------------------------------------------- */

/// `checkRecordUpdate cmp kwr ei recexpr fs eupd t` (`Rules/Term.hs:1224-1275`).
///
/// ```haskell
/// checkRecordUpdate cmp kwr ei recexpr fs eupd t = do
///   ifBlocked t (\ _ _ -> tryInfer) $ {-else-} \ _ t' -> do
///     caseMaybeM (isRecordType t') should $ \ (r, _pars, defn) -> do
///       v <- checkExpr' cmp recexpr t'
///       name <- freshNoName $ getRange recexpr
///       addLetBinding defaultArgInfo Inserted name v t' $ do
///         let projs = map' argFromDom $ _recFields defn
///         disambiguateRecordFields (map' _nameFieldA fs) (map' unArg projs)
///         let fs' = map' (\ (FieldAssignment x e) -> (x, Just e)) fs
///         let axs = map' argFromDom $ recordFieldNames defn
///         es  <- orderFieldsWarn ConORec r (const Nothing) axs fs'
///         let es'  = zipWith (replaceFields name ei) projs es
///         let erec = A.Rec kwr ei [ Left (FieldAssignment x e) | (Arg _ x, Just e) <- zip axs es' ]
///         checkExpr' cmp erec t
/// ```
///
/// An omitted *visible* field becomes `p name` (the old value's projection);
/// an omitted hidden one is left out of the desugared `record { … }`, whose
/// implicit insertion then gives it a fresh meta, as upstream does.
///
/// `disambiguateRecordFields` only stores highlighting
/// (`Interaction/Highlighting/Generate.hs`; see
/// [`crate::rules::record::check_record_expression`]), so it is absent.
///
/// `orderFieldsWarn`'s `TooManyFields`/`DuplicateFields` are benign warnings
/// (`crate::warning_pretty::record_field_warnings`): the spurious and the
/// later duplicate assignments are dropped, unchecked, as upstream drops them.
#[allow(clippy::too_many_arguments)]
fn check_record_update(
    tc: &mut Tc<'_>,
    cmp: Comparison,
    kw: &common::KwRange,
    info: &agda_syntax::info::ExprInfo,
    recexpr: &a::Expr,
    fs: &[a::Assign],
    eupd: &a::Expr,
    t: Type,
) -> TCM<TermId> {
    let tb = crate::reduce::whnf(tc, t.term)?;
    if matches!(tb, crate::syntax_internal::Blocked::Blocked(..)) {
        // ```haskell
        // tryInfer = do
        //   (_, trec) <- inferExpr recexpr
        //   ifBlocked trec (\ _ _ -> postpone) $ {-else-} \ _ _ -> do
        //     v <- checkExpr' cmp eupd trec
        //     coerce cmp v trec t
        // postpone = postponeTypeCheckingProblem_ $ CheckExpr cmp eupd t
        // ```
        let (_, trec) = infer_expr(tc, recexpr)?;
        let b = crate::reduce::whnf(tc, trec.term)?;
        if !matches!(b, crate::syntax_internal::Blocked::Blocked(..)) {
            let v = check_expr_cmp(tc, cmp, eupd, trec)?;
            return crate::conversion::coerce(tc, cmp, v, trec, t);
        }
        let expr = tc.st.exprs.intern(eupd);
        let ty = tc.st.terms.promote_ty(t);
        return crate::rules::postpone_type_checking_problem_(
            tc,
            crate::monad::state::TypeCheckingProblem::CheckExpr { cmp, expr, ty },
        );
    }
    let t1 = Type {
        sort: t.sort,
        term: *tb.value(),
    };
    // `should = typeError $ ShouldBeRecordType t`.
    let should = |tc: &mut Tc<'_>| {
        let p = tc.st.terms.promote_ty(t);
        type_error(tc, TypeError::ShouldBeRecordType(p))
    };
    // `isRecordType t'`: a `Def` of a record, mode-sensitively (`getConstInfo`),
    // as in [`check_record_where`].
    let Term::Def(r, _) = tc.st.terms.view(t1.term) else {
        return should(tc);
    };
    let fields: Vec<common::Arg<crate::syntax_internal::QNameId>> =
        match crate::opacity::visible_defn(tc.st, &tc.env, r) {
            Some(Defn::Record(rd)) => rd.fields.to_vec(),
            _ => return should(tc),
        };
    // `axs = map' argFromDom $ recordFieldNames defn`: the concrete names.
    let cxs: Vec<agda_syntax::concrete::Name> = fields
        .iter()
        .map(|f| tc.st.terms.qname(f.thing).name.concrete.clone())
        .collect();
    // `v <- checkExpr' cmp recexpr t'`.
    let v = check_expr_cmp(tc, cmp, recexpr, t1)?;
    // `es <- orderFieldsWarn ConORec r (const Nothing) axs fs'`
    // (`Rules/Term.hs:1251`): its warnings, under the update's own
    // `CheckExprCall cmp eupd t`.  `orderFields` then keeps the first
    // assignment of each official field (the `find` below) and drops the
    // rest unchecked.
    {
        let names: Vec<agda_syntax::concrete::Name> = fs.iter().map(|f| f.name.clone()).collect();
        crate::warning_pretty::record_field_warnings(tc, r, &cxs, &names, true, eupd, t);
    }
    // `name <- freshNoName $ getRange recexpr`.
    let name = crate::rules::lhs::fresh_no_name(tc, agda_syntax::position::HasRange::range(recexpr));
    let ei_range = info.0.clone();
    let mut assigns: Vec<a::RecordAssign> = Vec::with_capacity(fields.len());
    for (f, c) in fields.iter().zip(cxs.iter()) {
        // `fromMaybe (fill ax) $ lookup (unArg ax) uniq`, `fill = const Nothing`.
        if let Some(g) = fs.iter().find(|g| g.name == *c) {
            assigns.push(a::RecordAssign::Field(g.clone()));
            continue;
        }
        // `replaceFields name ei (Arg ai p) Nothing | visible ai = Just $
        //    A.App (A.defaultAppInfo $ getRange ei) (A.Proj ProjSystem $ unambiguous p)
        //          (defaultNamedArg $ A.Var name)`;
        // a hidden omitted field stays `Nothing` and is dropped.
        if !common::visible(f) {
            continue;
        }
        let pname = tc.st.terms.qname(f.thing).clone();
        let proj = a::Expr::App(Box::new(a::expr::App {
            info: agda_syntax::info::default_app_info(ei_range.clone()),
            fun: a::Expr::Proj(Box::new(a::expr::Proj {
                origin: common::ProjOrigin::ProjSystem,
                name: agda_syntax::abstract_syntax::name::AmbiguousQName::unambiguous(pname),
            })),
            arg: agda_syntax::common::default_named_arg(a::Expr::Var(Box::new(name.clone()))),
        }));
        assigns.push(a::RecordAssign::Field(a::Assign {
            name: c.clone(),
            expr: proj,
        }));
    }
    let erec = a::Expr::Rec(Box::new(a::expr::Rec {
        kw: kw.clone(),
        info: info.clone(),
        assigns: assigns.into(),
    }));
    // `addLetBinding defaultArgInfo Inserted name v t' $ … checkExpr' cmp erec t`.
    add_let_binding(tc, name.id, v, t1, common::Modality::default(), false, |tc| {
        check_expr_cmp(tc, cmp, &erec, t)
    })
}

/// A field-defining `let` of a `record where`, set aside by
/// [`check_record_where`]: the meta that stands for it, the expression to
/// check later, the binding's own type, its modality, and the `let`
/// bindings that were in scope where it was written.
struct DeferredField<'e> {
    idx: usize,
    meta: TermId,
    body: &'e a::Expr,
    ty: Type,
    modality: common::Modality,
    vars: Option<std::rc::Rc<crate::rules::VarStack>>,
}

/// `checkRecordWhere cmp kwr ei update decls fs e t` (`Rules/Term.hs:1327`).
///
/// Upstream's strategy, verbatim: every field-defining `LetBind` is bound to
/// a fresh *meta* of the binding's own type and its expression set aside;
/// the other bindings are checked on the spot; the synthesised `record { … }`
/// is checked under `reallyDontExpandLast`, which solves the binding types
/// from the field types without inserting hidden lambdas around the `A.Var`s
/// (Agda issue #7805); and then the set-aside expressions are checked against
/// those types and unified with their metas.  A meta that unification cannot
/// solve is an error or a leftover constraint, never a silent accept.
///
/// # What is refused
///
/// * `record e where …` — `checkUpdate`'s `Just exp0` arm needs
///   `checkRecordUpdate`'s field-filling, which is not ported
///   ([`check_expr_body`]'s `A.RecUpdate` arm refuses it for the same reason).
/// * an `instance` binding, for the reason [`crate::rules::record`]'s
///   `check_field_telescope` gives: the instance search collects no let-bound
///   candidates, and a missing candidate can turn an ambiguity into a unique
///   solution.
/// * a target type that is still blocked (`guessRecordType`), as
///   [`crate::rules::record::check_record_expression`] does.
pub(crate) fn check_record_where(
    tc: &mut Tc<'_>,
    cmp: Comparison,
    e: &a::Expr,
    kw: &common::KwRange,
    info: &agda_syntax::info::ExprInfo,
    update: Option<&a::Expr>,
    decls: &[a::LetBinding],
    fs: &[a::Assign],
    t: Type,
) -> TCM<TermId> {
    let instance_let = decls.iter().any(|b| match b {
        a::LetBinding::LetBind(lb) => matches!(lb.arg_info.hiding, common::Hiding::Instance(_)),
        a::LetBinding::LetAxiom(lb) => matches!(lb.arg_info.hiding, common::Hiding::Instance(_)),
        _ => false,
    });
    if instance_let {
        return Err(TCErr::NotImplemented(
            "an `instance` binding in a `record where` (a let-bound instance \
             candidate, InstanceArguments.hs:147)",
        ));
    }

    // `findtype cont = ifBlocked t (\_ t -> guessRecordType …) \_ t ->
    //   caseMaybeM (isRecordType t) (typeError $ ShouldBeRecordType t) cont`.
    let tb = crate::reduce::whnf(tc, t.term)?;
    if matches!(tb, crate::syntax_internal::Blocked::Blocked(..)) {
        // `guessRecordType tryinfer cmp e fnames t`.
        let fnames: Vec<agda_syntax::concrete::Name> = fs.iter().map(|f| f.name.clone()).collect();
        return crate::rules::record::guess_record_type(tc, cmp, e, &fnames, t, update);
    }
    let tred = *tb.value();
    let should_be_record = |tc: &mut Tc<'_>| {
        let p = tc.st.terms.promote_ty(Type {
            sort: t.sort,
            term: tred,
        });
        type_error(tc, TypeError::ShouldBeRecordType(p))
    };
    let Term::Def(r, _) = tc.st.terms.view(tred) else {
        return should_be_record(tc);
    };
    let fields: Vec<common::Arg<crate::syntax_internal::QNameId>> =
        // Mode-sensitive (`getConstInfo`): an abstract record outside its block is
        // not a record here.
        match crate::opacity::visible_defn(tc.st, &tc.env, r) {
            Some(Defn::Record(rd)) => rd.fields.to_vec(),
            _ => return should_be_record(tc),
        };
    // `cxs = map' unDom $ recordFieldNames defn`, and
    // `names = Map.fromList [ (aname, (idx, fname)) | FieldAssignment fname (A.Var aname) <- fs
    //                                               , Just idx <- Map.lookup fname recfs ]`.
    let cxs: Vec<agda_syntax::concrete::Name> = fields
        .iter()
        .map(|f| tc.st.terms.qname(f.thing).name.concrete.clone())
        .collect();
    let names: Vec<(a::name::NameId, usize)> = fs
        .iter()
        .filter_map(|f| match &f.expr {
            a::Expr::Var(x) => cxs.iter().position(|c| *c == f.name).map(|i| (x.id, i)),
            _ => None,
        })
        .collect();

    let field_qnames: Vec<a::name::QName> =
        fields.iter().map(|f| tc.st.terms.qname(f.thing).clone()).collect();

    let mut deferred: Vec<DeferredField<'_>> = Vec::new();
    record_where_bindings(tc, decls, &names, &mut deferred, &mut |tc, deferred| {
        // `checkUpdate cont`: the field assignments, with a record update's
        // missing fields filled in from the old value.
        //
        // ```haskell
        // Just exp0 -> do
        //   v    <- checkExpr' cmp exp0 t
        //   name <- freshNoName $ getRange exp0
        //   let here_keys = Set.fromList fnames
        //       proj n = A.App (A.defaultAppInfo $ getRange ei)
        //                  (A.Proj ProjSystem $ unambiguous n) (defaultNamedArg (A.Var name))
        //       fs' = [ Left (FieldAssignment fname (proj pname))
        //             | (fname, unDom -> pname) <- zip cxs (_recFields defn)
        //             , fname `Set.notMember` here_keys ]
        //   addLetBinding defaultArgInfo Inserted name v t $ cont (fs' ++! map' Left fs)
        // ```
        let mut assigns: Vec<a::RecordAssign> = Vec::new();
        let mut old: Option<(a::name::Name, TermId)> = None;
        if let Some(exp0) = update {
            let v = check_expr_cmp(tc, cmp, exp0, t)?;
            let r0 = agda_syntax::position::HasRange::range(exp0);
            let name = crate::rules::lhs::fresh_no_name(tc, r0);
            let r_ei = info.0.clone();
            for (fname, pname) in cxs.iter().zip(field_qnames.iter()) {
                if fs.iter().any(|f| f.name == *fname) {
                    continue;
                }
                let proj = a::Expr::App(Box::new(a::expr::App {
                    info: agda_syntax::info::default_app_info(r_ei.clone()),
                    fun: a::Expr::Proj(Box::new(a::expr::Proj {
                        origin: common::ProjOrigin::ProjSystem,
                        name: agda_syntax::abstract_syntax::name::AmbiguousQName::unambiguous(
                            pname.clone(),
                        ),
                    })),
                    arg: agda_syntax::common::default_named_arg(a::Expr::Var(Box::new(name.clone()))),
                }));
                assigns.push(a::RecordAssign::Field(a::Assign {
                    name: fname.clone(),
                    expr: proj,
                }));
            }
            old = Some((name, v));
        }
        assigns.extend(fs.iter().map(|f| a::RecordAssign::Field(f.clone())));
        // The synthesised `A.Rec kwr ei fs'`.
        let rec_e = a::Expr::Rec(Box::new(a::expr::Rec {
            kw: kw.clone(),
            info: info.clone(),
            assigns: assigns.into(),
        }));
        let go = |tc: &mut Tc<'_>, deferred: &mut Vec<DeferredField<'_>>| {
            check_record_where_body(tc, cmp, &rec_e, t, deferred)
        };
        match old {
            // `addLetBinding defaultArgInfo Inserted name v t`.
            Some((name, v)) => add_let_binding(tc, name.id, v, t, common::Modality::default(), false, |tc| {
                go(tc, deferred)
            }),
            None => go(tc, deferred),
        }
    })
}

/// The rest of [`check_record_where`] once `checkUpdate` has produced the
/// field assignments: check the synthesised record expression, then the
/// deferred field bindings (`Rules/Term.hs:1430-1449`).
fn check_record_where_body(
    tc: &mut Tc<'_>,
    cmp: Comparison,
    rec_e: &a::Expr,
    t: Type,
    deferred: &mut Vec<DeferredField<'_>>,
) -> TCM<TermId> {
    {
        // `out <- reallyDontExpandLast $ checkRecordExpression cmp fs' (A.Rec kwr ei fs') t ConORecWhere`.
        let a::Expr::Rec(rec) = rec_e else {
            return crate::monad::base::impossible();
        };
        let out = tc.scoped(
            |env| {
                env.flags.set_expand_last(false);
                env.flags.set_really_dont_expand_last(true);
            },
            |tc| {
                crate::rules::record::check_record_expression(
                    tc,
                    cmp,
                    &rec.assigns,
                    rec_e,
                    t,
                    common::ConOrigin::ConORecWhere,
                )
            },
        )?;
        // "Then we can go back and check the bindings", in field order
        // (`IntMap.toAscList`).
        deferred.sort_by_key(|d| d.idx);
        for d in deferred.iter() {
            // `checkit t = restore $ applyModalityToContext info $ checkExpr' CmpLeq e t`,
            // where `restore` keeps only the `let`s in scope at the binding.
            let vars = d.vars.clone();
            let m = d.modality.clone();
            let v = tc.scoped(
                |env| env.vars = vars,
                |tc| {
                    crate::rules::modality::apply_modality_to_context(tc, &m, |tc| {
                        check_expr_cmp(tc, Comparison::CmpLeq, d.body, d.ty)
                    })
                },
            )?;
            // `equalTerm ty meta v`.
            crate::conversion::equal_term(tc, d.ty, d.meta, v)?;
        }
        Ok(out)
    }
}

/// `check` from [`check_record_where`]: walk the bindings, deferring the
/// field-defining ones, and run `k` in the scope of all of them.
fn record_where_bindings<'e>(
    tc: &mut Tc<'_>,
    bs: &'e [a::LetBinding],
    names: &[(a::name::NameId, usize)],
    deferred: &mut Vec<DeferredField<'e>>,
    k: &mut dyn FnMut(&mut Tc<'_>, &mut Vec<DeferredField<'e>>) -> TCM<TermId>,
) -> TCM<TermId> {
    let Some((b, rest)) = bs.split_first() else {
        return k(tc, deferred);
    };
    if let a::LetBinding::LetBind(lb) = b {
        let x = lb.name.un_bind();
        if let Some(&(_, idx)) = names.iter().find(|(n, _)| *n == x.id) {
            // "We create the meta with the actual type of the binding, to make
            // sure that e.g. the user can choose to write a more general
            // signature than the record type demands."
            let ty = crate::rules::modality::work_on_types(tc, |tc| is_type_(tc, &lb.ty))?;
            // `lets <- Map.keysSet <$> viewTC eLetBindings`, for `restore`.
            let vars = tc.env.vars.clone();
            let m = lb.arg_info.modality.clone();
            // `(mv, v) <- applyModalityToContext info $ newValueMeta RunMetaOccursCheck CmpEq t`.
            let (_, v) = crate::rules::modality::apply_modality_to_context(tc, &m, |tc| {
                crate::meta_vars::new_value_meta_eta(tc, ty)
            })?;
            deferred.push(DeferredField {
                idx,
                meta: v,
                body: &lb.body,
                ty,
                modality: m.clone(),
                vars,
            });
            // `addLetBinding info UserWritten (A.unBind x) v t $ check bs …`.
            // `info` is the binding's `ArgInfo`, `instance` included.
            let inst = matches!(lb.arg_info.hiding, common::Hiding::Instance(_));
            return add_let_binding(tc, x.id, v, ty, m, inst, |tc| {
                record_where_bindings(tc, rest, names, deferred, k)
            });
        }
    }
    // "For any other bindings we can check them on the spot."
    check_let_binding(tc, b, |tc| record_where_bindings(tc, rest, names, deferred, k))
}

/* -------------------------------------------------------------------------- */
/* Lambdas                                                                    */
/* -------------------------------------------------------------------------- */

/// The `_` of `makeDomainFull (C.DomainFree x) = C.TBind r (singleton x)
/// (C.Underscore r Nothing) where r = getRange x` (`Syntax/Concrete.hs`),
/// which `toAbstractLam` applies to every binder: at the binder's range.
fn domain_free_underscore(x: &NamedArg<a::Binder>) -> a::Expr {
    let mut mi = agda_syntax::info::MetaInfo::empty();
    mi.range = agda_syntax::position::HasRange::range(x);
    a::Expr::Underscore(Box::new(mi))
}

/// `checkExpr' cmp (A.Lam i (domainFree …) e0) t` for an `A.DomainFree`
/// lambda: `checkExpr'` is `traceCall (CheckExprCall cmp e t)`, so upstream
/// makes a second call at the lambda's range, which the `Interactive`
/// highlighting level prints when that range is empty (`exprNoRange`).
/// Upstream's scope checker makes every binder `DomainFull`
/// (`toAbstractLam`'s `makeDomainFull`), so only a reflected lambda
/// (`ReflectedToAbstract`, origin `Reflected`) is domain-free there; this
/// port's scope checker leaves untyped binders domain-free, and those take
/// no second call.
fn domain_free_call<R>(
    tc: &mut Tc<'_>,
    b: &a::binding::DomainFree,
    e: &a::Expr,
    k: impl FnOnce(&mut Tc<'_>) -> TCM<R>,
) -> TCM<R> {
    if b.binder.info.origin == common::Origin::Reflected {
        hl_call(tc, e, k)
    } else {
        k(tc)
    }
}

/// `checkLambda`.
pub fn check_lambda(
    tc: &mut Tc<'_>,
    cmp: Comparison,
    b: &a::TypedBinding,
    body: &a::Expr,
    target: Type,
    // The whole `A.Lam`, for `trySeeingIfPath`'s postponement, which
    // re-posts it as a `CheckExpr`.
    whole: &a::Expr,
) -> TCM<TermId> {
    match b {
        a::TypedBinding::TLet(l) => {
            let bs: Vec<a::LetBinding> = l.bindings.clone().into_vec();
            check_let_bindings(tc, &bs, |tc| check_expr_cmp(tc, cmp, body, target))
        }
        a::TypedBinding::TBind(tb) => {
            let names: Vec<NamedArg<a::Binder>> = tb.names.clone().into_vec();
            // `checkAllIrrelevanceAllowed xs` (`Rules/Term.hs:545`).  A no-op
            // unless `--no-irrelevance`; `λ .x → e` is the shape it catches.
            for x in &names {
                crate::rules::modality::check_arg_irrelevance_allowed(tc, &x.info)?;
            }
            // "Consume @tac@" (`Rules/Term.hs:548-553`, issue #6783): a
            // user-supplied tactic on a lambda binder is an error, not
            // dropped.
            if let Some(tac) = tb.info.tactic.the_tactic_attribute() {
                // `setCurrentRange r $ typeError TacticAttributeNotAllowed`.
                let r = tac.range.clone();
                return tc.trace_range(crate::monad::base::CallRange::of(r), |tc| {
                    crate::rules::type_error(tc, TypeError::TacticAttributeNotAllowed)
                });
            }
            // ```haskell
            // checkLambda cmp b@(A.TBind r tac xps0 typ) body target = do
            //   (tel, tgt0) <- splitImplicitBinderT (List1.head xps0) target
            //   -- Andreas, 2020-03-25, issue #4481: since we have named lambdas now,
            //   -- we need to insert skipped hidden arguments.
            //   teleLam tel <$> addContext tel do
            //     checkLambda' cmp r tac xps0 typ body tgt0
            // ```
            //
            // This was missing, and its absence was a **wrong accept**: the
            // binder `{B = B}` in `λ _ {B = B} → B` against
            // `∀ a {A B : Set a} → Set a` was bound to the first hidden
            // domain, `A`, so `proj2 lzero {⊤} {⊥}` computed to `⊤` and
            // `~/agda/test/Fail/Issue4481`'s fake inconsistency proof
            // `agdaIsInconsistent : proj2 lzero {⊤} {⊥}; agdaIsInconsistent = _`
            // was accepted once `_` of a singleton type started being solved
            // by eta.  The file's second half, `λ _ {C = B} {A} → A` against
            // `{A B : Set} → Set`, is the `NoSuchName` arm: `[WrongHidingInLHS]`.
            //
            // `checkLambda'` (the path test, then the binders) runs on `tgt0`,
            // under the skipped binders, as upstream's does.
            let Some(first) = names.first() else {
                return check_lambda_binders(tc, cmp, &names, &tb.ty, body, target);
            };
            let (here, tgt0) = split_implicit_binder_t(tc, first, target)?;
            if here.is_empty() {
                return check_lambda_prime(tc, cmp, &names, &tb.ty, body, tgt0, whole);
            }
            // `addContext tel`, keeping the variable stack in step: the
            // skipped binders have no source name, but they occupy de Bruijn
            // slots.  `Tc::add_context_tele` alone left `VarStack` two short
            // under `λ {f = f} … → … α …` against `{x y : _} {f : _} → …`,
            // so every outer variable in the body resolved two slots off --
            // `α` became `x` (cubical `Categories.Displayed.Instances.Element`,
            // `ElementF`); with equal types that is a wrong accept.
            let v = crate::rules::data::add_context_tele_anon(tc, &here.entries.clone(), |tc| {
                check_lambda_prime(tc, cmp, &names, &tb.ty, body, tgt0, whole)
            })?;
            Ok(crate::telescope::tele_lam(&mut tc.st.terms, Tier::Scratch, &here, v))
        }
    }
}

/// `checkLambda' cmp r tac xps typ body target` (`Rules/Term.hs:530`), the
/// part after `splitImplicitBinderT`: the path test, then the binders.
///
/// `whole` is the lambda as written, which `trySeeingIfPath`'s postponement
/// re-posts; upstream rebuilds it as `A.Lam exprNoRange (A.DomainFull b)
/// body`, the same expression.  Re-checked under the skipped binders and
/// against `tgt0`, `splitImplicitBinderT` has nothing left to skip.
#[allow(clippy::too_many_arguments)]
fn check_lambda_prime(
    tc: &mut Tc<'_>,
    cmp: Comparison,
    names: &[NamedArg<a::Binder>],
    typ: &a::Expr,
    body: &a::Expr,
    target: Type,
    whole: &a::Expr,
) -> TCM<TermId> {
    {
        {
            // `checkLambda'`'s `trySeeingIfPath` (`Rules/Term.hs:576`):
            //
            //     possiblePath = numbinds == 1 && isUnderscore (unScope typ)
            //                    && isRelevant info && visible info
            //
            // tried after `useTargetType`, i.e. only when the target is not a
            // `Pi`:
            //
            //     trySeeingIfPath = do
            //       let postpone' blocker tgt =
            //             ifM (isNothing <$> cubicalOption) {-then-} (dontUseTargetType True)
            //                                               {-else-} $ postpone blocker tgt
            //       ifBlocked target postpone' $ \ _ t -> do
            //         ifNotM (isPathType <$> pathView t) (dontUseTargetType False) {-else-} do
            //           checkPath (List1.head xps) typ body t
            //
            // The postponement is not an optimisation under `--cubical`: a
            // lambda against `?B y` that is elaborated as a function *now*
            // cannot become a path when `?B` turns out to be `λ x → x ≡ y`,
            // so `(y , λ i → y) : Σ A (λ x → x ≡ y)` is rejected without it.
            if let [x] = names {
                let possible_path = matches!(scoped_expr(typ), a::Expr::Underscore(_))
                    && common::is_relevant(&x.info.modality)
                    && common::visible(&x.info.hiding);
                if possible_path {
                    let tgt = crate::reduce::whnf(tc, target.term)?;
                    if let crate::syntax_internal::Blocked::Blocked(blocker, _) = &tgt {
                        if tc.st.pragma_options().cubical.is_some()
                            && !matches!(tc.st.terms.view(*tgt.value()), Term::Pi(..))
                        {
                            let expr = tc.st.exprs.intern(whole);
                            let ty = tc.st.terms.promote_ty(target);
                            return crate::rules::postpone_type_checking_problem(
                                tc,
                                crate::monad::state::TypeCheckingProblem::CheckExpr {
                                    cmp,
                                    expr,
                                    ty,
                                },
                                blocker.clone(),
                            );
                        }
                    }
                    let tw = Type {
                        sort: target.sort,
                        term: tgt.ignore(),
                    };
                    if !matches!(tc.st.terms.view(tw.term), Term::Pi(..))
                        && crate::monad::builtin::path_view(tc, tw).is_path_type()
                    {
                        return check_path(tc, x, body, tw);
                    }
                }
            }
            check_lambda_binders(tc, cmp, names, typ, body, target)
        }
    }
}

/// `checkPath xp typ body ty` (`Rules/Term.hs:466`): a lambda against a path
/// type is an interval abstraction whose endpoints must be the path's.
///
/// ```haskell
/// checkPath xp typ body ty = do
///  case (A.extractPattern $ namedArg xp) of
///   Just{}  -> setCurrentRange xp $ typeError PatternInPathLambda
///   Nothing -> do
///     PathType s path level typ lhs rhs <- pathView ty
///     interval <- primIntervalType
///     v <- addContext ([x], interval) $
///            checkExpr body (El (raise 1 s) (raise 1 (unArg typ) `apply` [argN $ var 0]))
///     iZero <- primIZero
///     iOne  <- primIOne
///     let lhs' = subst 0 iZero v
///         rhs' = subst 0 iOne  v
///     let t = Lam info $ Abs (namedArgName x) v
///     let btyp i = El s (unArg typ `apply` [argN i])
///     locallyTC eRange (const noRange) $ blockTerm ty $ setCurrentRange body $ do
///       equalTerm (btyp iZero) lhs' (unArg lhs)
///       equalTerm (btyp iOne) rhs' (unArg rhs)
///       return t
/// ```
fn check_path(
    tc: &mut Tc<'_>,
    xp: &NamedArg<a::Binder>,
    body: &a::Expr,
    ty: Type,
) -> TCM<TermId> {
    if xp.thing.thing.pattern.is_some() {
        // `setCurrentRange xp $ typeError PatternInPathLambda`.
        let r = agda_syntax::position::HasRange::range(xp);
        return tc.trace_range(crate::monad::base::CallRange::of(r), |tc| {
            crate::rules::type_error(tc, crate::monad::base::TypeError::PatternInPathLambda)
        });
    }
    let crate::monad::builtin::PathView::PathType {
        sort: s,
        ty: (_, typ),
        lhs: (_, lhs),
        rhs: (_, rhs),
        ..
    } = crate::monad::builtin::path_view(tc, ty)
    else {
        return crate::monad::base::impossible();
    };
    let n = xp.thing.thing.name.un_bind().clone();
    let xs = sym(&n.to_arg_name());
    let interval = crate::primitive::cubical::base::prim_interval_type(tc)?;
    let info = tc
        .st
        .terms
        .intern_arg_info(agda_syntax::common::default_arg_info());
    let dom = mk_dom(tc, &agda_syntax::common::default_arg_info(), interval);
    // `El (raise 1 s) (raise 1 typ `apply` [argN $ var 0])`.
    let raise1 = crate::substitute::raise_s(&mut tc.st.terms, 1);
    let s1 = crate::substitute::apply_subst_sort(&mut tc.st.terms, Tier::Scratch, raise1, s);
    let typ1 = crate::substitute::apply_subst_term(&mut tc.st.terms, Tier::Scratch, raise1, typ);
    let v0 = tc.st.terms.var(Tier::Scratch, 0, &[]);
    let body_ty = Type {
        sort: s1,
        term: crate::substitute::apply_elims(
            &mut tc.st.terms,
            Tier::Scratch,
            typ1,
            &[crate::syntax_internal::Elim::Apply(info, v0)],
        ),
    };
    let v = add_context_var(tc, Some(n.id), CxEntry { name: xs, dom }, |tc| {
        check_expr(tc, body, body_ty)
    })?;
    let i0 = crate::primitive::cubical::base::prim_izero(tc)?;
    let i1 = crate::primitive::cubical::base::prim_ione(tc)?;
    let rho0 = crate::substitute::singleton_s(&mut tc.st.terms, i0);
    let lhs_v = crate::substitute::apply_subst_term(&mut tc.st.terms, Tier::Scratch, rho0, v);
    let rho1 = crate::substitute::singleton_s(&mut tc.st.terms, i1);
    let rhs_v = crate::substitute::apply_subst_term(&mut tc.st.terms, Tier::Scratch, rho1, v);
    let xinfo = tc.st.terms.intern_arg_info(xp.info.clone());
    let t = tc.st.terms.lam(Tier::Scratch, xinfo, Abs::abs(xs, v));
    let btyp = |tc: &mut Tc<'_>, i: TermId| Type {
        sort: s,
        term: crate::substitute::apply_elims(
            &mut tc.st.terms,
            Tier::Scratch,
            typ,
            &[crate::syntax_internal::Elim::Apply(info, i)],
        ),
    };
    // `locallyTC eRange (const noRange) $ blockTerm ty $ setCurrentRange body $ do …`
    // (`Rules/Term.hs:484-487`).  `blockTerm` (`MetaVars.hs:552-555`) is a
    // fresh problem plus `blockTermOnProblem`: while an endpoint comparison
    // is pending, the caller gets a blocked twin instead of the lambda.
    //
    // The twin is what a later conversion meets.  In
    // `help : (λ i → ∣ loop i ∣ₕ +ₖ (-ₖ ∣ loop i ∣ₕ)) ≡ refl` the lambda's
    // body is itself blocked (`_b i`), and the body of `help` has the type
    // `cong₂ _+ₖ_ p q ≡ refl`.  With the lambda blocked, `_twin := cong₂ …`
    // solves the whole path; with the bare `λ i → _b i`, eta reaches the
    // endpoint `_b i0` first, which nothing can solve
    // (`Cubical.ZCohomology.GroupStructure`, `rCancelₖ`).
    let pid = crate::constraints::new_problem(tc, |tc| {
        // `setCurrentRange body`: the endpoint errors are reported at the
        // body.
        let br = agda_syntax::position::HasRange::range(body);
        tc.trace_range(crate::monad::base::CallRange::of(br.clone()), |tc| {
            crate::error_pretty::set_range_call(
                tc,
                || br,
                |tc| {
                    let b0 = btyp(tc, i0);
                    crate::conversion::equal_term(tc, b0, lhs_v, lhs)?;
                    let b1 = btyp(tc, i1);
                    crate::conversion::equal_term(tc, b1, rhs_v, rhs)
                },
            )
        })
    })?;
    // The blocked meta is made under `eRange = noRange`.
    tc.scoped(
        |e| std::rc::Rc::make_mut(&mut e.cold).range = crate::monad::base::RangeId::NONE,
        |tc| crate::meta_vars::block_term_on_problem(tc, ty, t, pid),
    )
}

/// `splitImplicitBinderT narg ty` (`Implicit.hs:49`).
///
/// ```haskell
/// splitImplicitBinderT narg ty = do
///   TelV tel ty0 <- telViewUpTo' (-1) (not . visible) ty
///   case tel of
///     EmptyTel -> pure (EmptyTel, ty)
///     _ -> setCurrentRange narg case insertImplicit narg $ telToList tel of
///       BadImplicits   -> typeError WrongHidingInLHS
///       NoSuchName x   -> typeError WrongHidingInLHS
///       ImpInsert doms ->
///         let (here, there) = splitTelescopeAt (length doms) tel
///         in pure (here, abstract there ty0)
/// ```
///
/// and `insertImplicit'` (`Implicit.hs:229`) over the non-visible prefix: a
/// visible binder takes all of it; a named one takes everything before the
/// first domain with its name *and* hiding (`bareNameWithDefault "_" dom`,
/// which is [`crate::rules::application::dom_label`]), `NoSuchName` if there
/// is none; an unnamed hidden one takes everything before the first domain
/// with its hiding, `BadImplicits` if there is none.  Since every domain in
/// the prefix is non-visible, `takeHiddenUntil`'s "or a visible argument"
/// stop never fires inside it.
fn split_implicit_binder_t(
    tc: &mut Tc<'_>,
    narg: &NamedArg<a::Binder>,
    ty: Type,
) -> TCM<(Telescope, Type)> {
    // `telViewUpTo' (-1) (not . visible) ty`, reducing before each step.
    // `labels[j]` is entry `j`'s `bareNameWithDefault "_"`.
    let mut tel = Tele::empty();
    let mut labels: Vec<agda_utils::Symbol> = Vec::new();
    let mut t = ty;
    loop {
        let red = tc.add_context_tele(&tel.clone(), |tc| crate::reduce::reduce(tc, t.term))?;
        t = Type { sort: t.sort, term: red };
        let Term::Pi(d, cod) = tc.st.terms.view(t.term) else {
            break;
        };
        let info = tc.st.terms.dom(d).info;
        if common::visible(&tc.st.terms.arg_info(info).hiding) {
            break;
        }
        labels.push(crate::rules::application::dom_label(tc, d, cod.name));
        tel.extend(cod.name, d);
        t = body_of(tc, cod);
    }
    if tel.is_empty() {
        return Ok((Tele::empty(), ty));
    }
    let n = tel.len();
    let k = if common::visible(&narg.info.hiding) {
        // `visible a = ImpInsert $! takeWhile' notVisible ts`.
        n
    } else {
        let hid = |tc: &Tc<'_>, j: usize| {
            let info = tc.st.terms.dom(tel.entries[j].dom).info;
            common::same_hiding(&tc.st.terms.arg_info(info).hiding, &narg.info.hiding)
        };
        let found = match narg.thing.name.as_ref() {
            // `Just x <- bareNameOf a`: `x == unDom t && sameHiding a t`.
            Some(nm) => {
                let x = nm.thing.thing;
                (0..n).find(|&j| labels[j] == x && hid(tc, j))
            }
            // `takeHiddenUntil (sameHiding a) ts`.
            None => (0..n).find(|&j| hid(tc, j)),
        };
        // `NoSuchName x` / `BadImplicits` → `typeError WrongHidingInLHS`.
        let Some(k) = found else {
            // `setCurrentRange narg` (`Implicit.hs:61`).
            let r = crate::monad::base::CallRange::of(agda_syntax::position::HasRange::range(&narg.thing.thing));
            return tc.trace_range(r, |tc| type_error(tc, TypeError::WrongHidingInLHS));
        };
        k
    };
    // `splitTelescopeAt k tel`; `abstract there ty0`.
    let here = Tele { entries: tel.entries[..k].to_vec() };
    let there = Tele { entries: tel.entries[k..].to_vec() };
    let rest = crate::telescope::tele_pi(&mut tc.st.terms, Tier::Scratch, &there, t);
    Ok((here, rest))
}

/// `addTypedPatterns` (`Rules/Term.hs:446-455`): after a binding's names are
/// in the context, bind the patterns of its pattern binders as `let`s of the
/// bound variables.
///
/// ```haskell
/// addTypedPatterns xps ret = do
///   let ps  = List1.mapMaybe (A.extractPattern . namedArg) xps
///       lbs = map' letBinding ps
///       letBinding (p, n) = A.LetPatBind (A.LetRange r) defaultArgInfo p (A.Var $ A.unBind n)
///   checkLetBindings' lbs ret
/// ```
///
/// `λ (a , b) → e` is thereby `λ x → let (a , b) = x in e`, checked by the
/// `let` pattern binding rule (`check_let_pat_bind`).
pub(crate) fn add_typed_patterns<R>(
    tc: &mut Tc<'_>,
    xps: &[&NamedArg<a::Binder>],
    k: impl FnOnce(&mut Tc<'_>) -> TCM<R>,
) -> TCM<R> {
    let lbs: Vec<a::LetBinding> = xps
        .iter()
        .filter_map(|x| {
            let b = &x.thing.thing;
            let p = b.pattern.as_ref()?;
            let n = b.name.un_bind().clone();
            Some(a::LetBinding::LetPatBind(Box::new(a::binding::LetPatBind {
                info: agda_syntax::info::LetInfo::new(agda_syntax::position::HasRange::range(&n)),
                arg_info: common::default_arg_info(),
                pattern: (**p).clone(),
                body: a::Expr::Var(Box::new(n)),
            })))
        })
        .collect();
    if lbs.is_empty() {
        return k(tc);
    }
    // `checkLetBindings'`, not `checkLetBindings`: no `CheckLetBinding` call
    // (so nothing printed at the `Interactive` highlighting level).
    check_let_bindings_untraced(tc, &lbs, k)
}

/// `checkLetBindings' = foldr ((.) . checkLetBinding') id`
/// (`Rules/Term.hs:1984`).
fn check_let_bindings_untraced<R>(
    tc: &mut Tc<'_>,
    bs: &[a::LetBinding],
    k: impl FnOnce(&mut Tc<'_>) -> TCM<R>,
) -> TCM<R> {
    match bs.split_first() {
        None => k(tc),
        Some((b, rest)) => check_let_binding_(tc, b, move |tc| check_let_bindings_untraced(tc, rest, k)),
    }
}

/// The worker: check `λ xs : typ → body` against `target`, one name at a time.
///
/// This merges upstream's `useTargetType` and `dontUseTargetType`: the target
/// is used when it whnfs to a `Pi` of matching hiding, and a speculative `Pi`
/// is built from `typ` otherwise.
fn check_lambda_binders(
    tc: &mut Tc<'_>,
    cmp: Comparison,
    names: &[NamedArg<a::Binder>],
    typ: &a::Expr,
    body: &a::Expr,
    target: Type,
) -> TCM<TermId> {
    if names.len() > 1 {
        return check_lambda_dont_use_target(tc, cmp, names, typ, body, target);
    }
    let Some((x, rest)) = names.split_first() else {
        return check_expr_cmp(tc, cmp, body, target);
    };
    let n = x.thing.thing.name.un_bind().clone();
    let xs = sym(&n.to_arg_name());

    // Does the target already tell us the domain?
    let tgt = crate::reduce::whnf(tc, target.term)?.ignore();
    if let Term::Pi(d, cod) = tc.st.terms.view(tgt) {
        let di = tc.st.terms.dom(d).info;
        let dh = tc.st.terms.arg_info(di).hiding;
        if common::same_hiding(&dh, &x.info.hiding) {
            // `useTargetType`.
            let a = dom_type(tc, d);
            // "Andreas, 2015-05-28 Issue 1523: Ensure we are not stepping
            // under a possibly non-existing size": `checkSizeLtSat $ unEl a`
            // (`Rules/Term.hs:671`).
            crate::sized_types::check_size_lt_sat(tc, a.term)?;
            // `(pid, argT) <- newProblem $ isTypeEqualTo typ a`
            // (`Rules/Term.hs:672-676`): "We only need to block the final
            // term on the argument type comparison. The body will be blocked
            // if necessary. We still want to compare the argument types
            // first, so we spawn a new problem for that check."
            //
            // A problem even when the binder has no ascription and there is
            // nothing to compare: `newProblem` ends with
            // `solveAwakeConstraints` (`Constraints.hs:199-205`), so the
            // awake constraints are solved *before* the body is checked.
            // That order is observable.  Four postponed lambdas woken
            // together (`iso f g s r` against a blocked `Iso ?A ?B`) are
            // solved nested, each at the head of the one before; solved
            // after the body instead, `s`'s body had already parked
            // `g (f a) = a`, and it was retried between `g`'s solution and
            // `f`'s, where injectivity of `g` refutes it
            // (`Cubical.Data.Fin.LehmerCode`, `lehmerSucEquiv`).
            let mut argt = None;
            let pid = crate::constraints::new_problem(tc, |tc| {
                argt = Some(is_type_equal_to(tc, typ, a)?);
                Ok(())
            })?;
            let Some(argt) = argt else {
                return crate::monad::base::impossible();
            };
            // `info <- lambdaModalityCheck dom info`.  Soundness, not cosmetics:
            // `λ x → x` against `(@0 x : A) → A` must bind `x` *erased*, or the
            // guard on the body's `x` never fires.
            let (dm, dann) = {
                let dinfo = tc.st.terms.dom(d).info;
                let ai = tc.st.terms.arg_info(dinfo);
                (ai.modality.clone(), ai.annotation.clone())
            };
            let xinfo =
                crate::rules::modality::lambda_modality_check(tc, &dm, &dann, &x.info)?;
            let d2 = mk_dom(tc, &xinfo, argt);
            let cod_ty = body_of(tc, cod);
            // `addContext (xs, …) $ addTypedPatterns xps $ checkExpr' cmp body btyp`,
            // through `lambdaAddContext x (absName b)`: "take name from
            // function type if lambda name is `_`" (issue #630).  Only the
            // context entry is renamed; the lambda keeps its own binder.
            // The `String` instance of `addContext` makes a *fresh* name
            // (`freshName_`, not in scope), so the entry must not carry the
            // binder's id either: that id is the scope checker's `_` local,
            // and the printer would spell the variable `_` (`Issue630`).
            let no_name = agda_syntax::concrete::name::IsNoName::is_no_name(&n);
            let (ctx_id, ctx_name) = if no_name { (None, cod.name) } else { (Some(n.id), xs) };
            let v = add_context_var(
                tc,
                ctx_id,
                CxEntry { name: ctx_name, dom: d2 },
                |tc| {
                    add_typed_patterns(tc, &[x], |tc| {
                        check_lambda_binders(tc, cmp, rest, typ, body, cod_ty)
                    })
                },
            )?;
            // `return $ Lam info $ Abs (namedArgName x) v`, with `info` the
            // binder's own (after `lambdaModalityCheck`): its origin is what
            // tells the printer a section's lambda from a written one.
            let li = tc.st.terms.dom(d2).info;
            let lam = tc.st.terms.lam(Tier::Scratch, li, Abs::abs(xs, v));
            // `blockTermOnProblem target (Lam info $ Abs (namedArgName x) v) pid`
            // (`Rules/Term.hs:680`).
            return crate::meta_vars::block_term_on_problem(tc, target, lam, pid);
        }
        if common::not_visible(&dh) && common::visible(&x.info.hiding) {
            // The target wants an implicit argument the lambda does not bind:
            // insert one.  (`tryInsertHiddenLambda`, reached from here because
            // the recursion bypasses `checkExpr`.)
            let cod_ty = body_of(tc, cod);
            let name = cod.name;
            let v = add_context_var(tc, None, CxEntry { name, dom: d }, |tc| {
                check_lambda_binders(tc, cmp, names, typ, body, cod_ty)
            })?;
            let li = set_origin_inserted(tc, di);
            return Ok(tc.st.terms.lam(Tier::Scratch, li, Abs::abs(name, v)));
        }
        // Hiding mismatch the other way round: the lambda binds an implicit the
        // type does not have.  Upstream reaches this two ways and raises the
        // same thing from both: `useTargetType`'s
        // `unless (sameHiding dom info) $ typeError $ WrongHidingInLambda
        // target` (`Rules/Term.hs:660`) and `insertHiddenLambdas`'
        // `if visible h' then typeError $ WrongHidingInLambda target`
        // (`Rules/Term.hs:857`).  It was a `GenericError`, which `agda-cli`
        // will not tag, so `test/Fail/WrongHidingInLambda` — whose golden is
        // `error: [WrongHidingInLambda]` — exited 86 while rejecting for
        // exactly the golden's reason.
        return type_error(tc, TypeError::WrongHidingInLambda);
    }

    // `trySeeingIfPath` (`Rules/Term.hs:575`): a lambda against a path type is
    // `checkPath`, which is not ported.  Falling through to
    // `dontUseTargetType` would build a `Pi` and report the mismatch with the
    // path as `[UnequalTypes]` — a wrong rejection with a real error name on a
    // program upstream accepts (`test/Succeed/Issue6185`'s `p a i = …`).
    let tgt_ty = Type {
        sort: target.sort,
        term: tgt,
    };
    if crate::monad::builtin::path_view(tc, tgt_ty).is_path_type() {
        return Err(TCErr::NotImplemented(
            "a lambda checked against a path type (Rules/Term.hs checkPath)",
        ));
    }

    // `dontUseTargetType`: build the function type from the ascribed domain.
    // `argsT <- workOnTypes $ isType_ typ`.
    let argst = crate::rules::modality::work_on_types(tc, |tc| is_type_(tc, typ))?;
    // "If argsT is a SizeLt, it must be non-empty to avoid non-termination"
    // (`Rules/Term.hs:623`).
    crate::sized_types::check_size_lt_sat(tc, argst.term)?;
    let d = mk_dom(tc, &x.info, argst);
    let di = tc.st.terms.dom(d).info;
    let attempt = |tc: &mut Tc<'_>| -> TCM<(Type, TermId)> {
        add_context_var(tc, Some(n.id), CxEntry { name: xs, dom: d }, |tc| {
            let t1 = new_type_meta(tc)?;
            let v = add_typed_patterns(tc, &[x], |tc| {
                check_lambda_binders(tc, cmp, rest, typ, body, t1)
            })?;
            crate::monad::TCM::Ok((t1, v))
        })
    };
    // `postponeOnBlockedPattern` (`Rules/Term.hs:624-633`, #4261); see
    // [`check_lambda_dont_use_target`], which this single-binder path is
    // the `numbinds == 1` case of.
    let (target0, lam) = if x.thing.thing.pattern.is_some() {
        match catch_illtyped_pattern_blocked_on_meta(tc, attempt)? {
            Ok((t1, v)) => {
                let target0 = mk_pi_lam(tc, d, xs, t1)?;
                (target0, tc.st.terms.lam(Tier::Scratch, di, Abs::abs(xs, v)))
            }
            Err(blocker) => {
                let t1 = add_context_var(tc, Some(n.id), CxEntry { name: xs, dom: d }, |tc| {
                    crate::rules::modality::work_on_types(tc, new_type_meta)
                })?;
                let tgt = mk_pi_lam(tc, d, xs, t1)?;
                let e = a::Expr::Lam(Box::new(a::expr::Lam {
                    info: agda_syntax::info::expr_no_range(),
                    binding: a::LamBinding::DomainFull(Box::new(a::mk_t_bind(
                        agda_syntax::position::Range::None,
                        agda_utils::List1::cons(x.clone(), rest.to_vec()),
                        typ.clone(),
                    ))),
                    body: body.clone(),
                }));
                let expr = tc.st.exprs.intern(&e);
                let ty = tc.st.terms.promote_ty(tgt);
                let w = crate::rules::postpone_type_checking_problem(
                    tc,
                    crate::monad::state::TypeCheckingProblem::CheckExpr { cmp, expr, ty },
                    blocker,
                )?;
                (tgt, w)
            }
        }
    } else {
        let (t1, v) = attempt(tc)?;
        let target0 = mk_pi_lam(tc, d, xs, t1)?;
        (target0, tc.st.terms.lam(Tier::Scratch, di, Abs::abs(xs, v)))
    };
    if common::not_visible(&x.info.hiding) {
        // "Do not coerce hidden lambdas" (`Rules/Term.hs:647-650`):
        // `pid <- newProblem_ $ leqType target0 target` and then
        // `blockTermOnProblem target w pid`.
        let pid = crate::constraints::new_problem(tc, |tc| {
            crate::conversion::leq_type(tc, target0, target)
        })?;
        let r = crate::meta_vars::block_term_on_problem(tc, target, lam, pid)?;
        refuse_if_speculated_target_open(tc, target)?;
        Ok(r)
    } else {
        let r = crate::conversion::coerce(tc, cmp, lam, target0, target)?;
        refuse_if_speculated_target_open(tc, target)?;
        Ok(r)
    }
}

/// `dontUseTargetType`'s speculated function type was compared with a
/// target that does not reduce to a function type (a meta's application, as
/// a rule), and the target is still blocked afterwards.  Whether the
/// comparison solves the meta now or leaves it for later decides whether
/// the next lambda against the same meta is checked `useTargetType` or
/// `dontUseTargetType`, and only the latter prints `isType_`'s
/// `highlightAsTypeChecked` at each binder.  This port leaves such metas
/// open where upstream solves them (pruning the speculated type's metas;
/// `test/Succeed/Issue3960i`), so the `Interactive` level refuses.
fn refuse_if_speculated_target_open(tc: &mut Tc<'_>, target: Type) -> TCM<()> {
    if crate::interaction::highlighting::interactive(tc) {
        let t = crate::reduce::whnf(tc, target.term)?;
        if matches!(t, crate::syntax_internal::Blocked::Blocked(..)) {
            crate::interaction::highlighting::refuse_interactive(
                tc,
                "a lambda's speculated function type against a target left blocked (Rules/Term.hs dontUseTargetType)",
            );
        }
    }
    Ok(())
}

/// `checkLambda'`'s `dontUseTargetType` (`Rules/Term.hs`), which is what a
/// binding with **more than one name** always takes:
///
/// ```haskell
/// checkLambda' cmp r tac xps typ body target = do
///   TelV tel btyp <- telViewUpTo numbinds target
///   if size tel < numbinds || numbinds /= 1
///     then (if possiblePath then trySeeingIfPath else dontUseTargetType)
///     else useTargetType tel btyp
///   where
///     dontUseTargetType = do
///       argsT <- workOnTypes $ isType_ typ
///       let tel = namedBindsToTel xps argsT
///       …
///       t1 <- addContext (xps, argsT) $ workOnTypes newTypeMeta_
///       if notVisible info || any notVisible xps then do
///         pid <- newProblem_ $ leqType (telePi tel t1) target
///         v <- addContext (xps, argsT) $ checkExpr body t1
///         blockTermOnProblem target (teleLam tel v) pid
///       else do
///         v <- addContext (xps, argsT) $ checkExpr body t1
///         coerce cmp (teleLam tel v) (telePi tel t1) target
/// ```
///
/// The point is `isType_ typ` **once**: every name in `λ .{x y z : _} → P x`
/// shares one type, so solving `x`'s solves `y`'s and `z`'s.  This port used
/// to re-check `typ` per name, which gave `y` and `z` fresh, unconstrained
/// type metas — `[UnsolvedMetaVariables]` on
/// `~/agda/test/Succeed/IrrelevantLambda`.
fn check_lambda_dont_use_target(
    tc: &mut Tc<'_>,
    cmp: Comparison,
    names: &[NamedArg<a::Binder>],
    typ: &a::Expr,
    body: &a::Expr,
    target: Type,
) -> TCM<TermId> {
    use crate::rules::{VarEntry, VarStack};
    let argst = crate::rules::modality::work_on_types(tc, |tc| is_type_(tc, typ))?;
    // `checkSizeLtSat $ unEl argsT` (`Rules/Term.hs:623`).
    crate::sized_types::check_size_lt_sat(tc, argst.term)?;
    // `namedBindsToTel xps argsT`: entry `j` is `argsT` raised past the `j`
    // binders before it.  The abstract names go on the variable stack in the
    // same order, as `add_context_var` would push them one at a time.
    let mut tel = Tele::empty();
    let mut vars = tc.env.vars.clone();
    let mut any_hidden = false;
    for (j, x) in names.iter().enumerate() {
        let n = x.thing.thing.name.un_bind().clone();
        let s = sym(&n.to_arg_name());
        let rho = crate::substitute::raise_s(&mut tc.st.terms, j as u32);
        let aj = crate::substitute::apply_subst_type(&mut tc.st.terms, Tier::Scratch, rho, argst);
        let d = mk_dom(tc, &x.info, aj);
        any_hidden |= common::not_visible(&x.info.hiding);
        let modality = {
            let info = tc.st.terms.dom(d).info;
            tc.st.terms.arg_info(info).modality.clone()
        };
        tel.extend(s, d);
        vars = Some(VarStack::push(
            &vars,
            VarEntry::Bound { name: Some(n.id), modality },
        ));
    }
    // `telePi tel t1`, innermost binder first, through `mk_pi` so that each
    // step computes its sort (and `hasPTSRule`) exactly as a single binder
    // does.
    let tele_pi = |tc: &mut Tc<'_>, t1: Type| -> TCM<Type> {
        let mut pi = t1;
        for (k, e) in tel.entries.iter().enumerate().rev() {
            let prefix = Tele { entries: tel.entries[..k].to_vec() };
            let (d, name) = (e.dom, e.name);
            pi = tc.add_context_tele(&prefix, |tc| mk_pi_lam(tc, d, name, pi))?;
        }
        Ok(pi)
    };
    let has_pattern = names.iter().any(|x| x.thing.thing.pattern.is_some());
    // `postponeOnBlockedPattern` (`Rules/Term.hs:624-633`, Jesper 2019-12-17,
    // #4261): a record pattern whose type is blocked is caught *here*, where
    // the metas made for `argsT` still exist, and the lambda is postponed at
    // the speculative type `telePi tel t1` with a fresh `t1`.  Caught higher
    // up, the reset would forget `argsT`'s metas and the error would be
    // re-raised (`test/Succeed/Issue4261`).  Only a binder with a pattern
    // runs the left-hand-side checker, so only then is the undo mark taken.
    let attempt = |tc: &mut Tc<'_>| -> TCM<(Type, TermId)> {
        tc.add_context_tele(&tel.clone(), |tc| {
            tc.scoped(
                |e| e.vars = vars.clone(),
                |tc| -> TCM<(Type, TermId)> {
                    // `addContext (xps, argsT) $ addTypedPatterns xps $ do …`
                    // (`Rules/Term.hs:642`).
                    let xps: Vec<&NamedArg<a::Binder>> = names.iter().collect();
                    add_typed_patterns(tc, &xps, |tc| {
                        let t1 = crate::rules::modality::work_on_types(tc, new_type_meta)?;
                        let v = check_expr(tc, body, t1)?;
                        Ok((t1, v))
                    })
                },
            )
        })
    };
    let (pi, lam) = if has_pattern {
        match catch_illtyped_pattern_blocked_on_meta(tc, attempt)? {
            Ok((t1, v)) => {
                let pi = tele_pi(tc, t1)?;
                (pi, crate::telescope::tele_lam(&mut tc.st.terms, Tier::Scratch, &tel, v))
            }
            Err(x) => {
                // `t1 <- addContext (xs, argsT) $ workOnTypes newTypeMeta_`.
                let t1 = tc.add_context_tele(&tel.clone(), |tc| {
                    tc.scoped(
                        |e| e.vars = vars.clone(),
                        |tc| crate::rules::modality::work_on_types(tc, new_type_meta),
                    )
                })?;
                let tgt = tele_pi(tc, t1)?;
                // `e = A.Lam A.exprNoRange (A.DomainFull b) body`.
                let Some(xs) = agda_utils::List1::from_vec(names.to_vec()) else {
                    return crate::monad::base::impossible();
                };
                let e = a::Expr::Lam(Box::new(a::expr::Lam {
                    info: agda_syntax::info::expr_no_range(),
                    binding: a::LamBinding::DomainFull(Box::new(a::mk_t_bind(
                        agda_syntax::position::Range::None,
                        xs,
                        typ.clone(),
                    ))),
                    body: body.clone(),
                }));
                let expr = tc.st.exprs.intern(&e);
                let ty = tc.st.terms.promote_ty(tgt);
                let w = crate::rules::postpone_type_checking_problem(
                    tc,
                    crate::monad::state::TypeCheckingProblem::CheckExpr { cmp, expr, ty },
                    x,
                )?;
                (tgt, w)
            }
        }
    } else {
        let (t1, v) = attempt(tc)?;
        let pi = tele_pi(tc, t1)?;
        (pi, crate::telescope::tele_lam(&mut tc.st.terms, Tier::Scratch, &tel, v))
    };
    if any_hidden {
        // `pid <- newProblem_ $ leqType target0 target` and
        // `blockTermOnProblem target w pid` (`Rules/Term.hs:647-650`).
        let pid = crate::constraints::new_problem(tc, |tc| {
            crate::conversion::leq_type(tc, pi, target)
        })?;
        let r = crate::meta_vars::block_term_on_problem(tc, target, lam, pid)?;
        refuse_if_speculated_target_open(tc, target)?;
        Ok(r)
    } else {
        let r = crate::conversion::coerce(tc, cmp, lam, pi, target)?;
        refuse_if_speculated_target_open(tc, target)?;
        Ok(r)
    }
}

/// `absBody`: the body of an `Abs<Type>`, raised if it is a `NoAbs`.
pub(crate) fn body_of(tc: &mut Tc<'_>, b: Abs<Type>) -> Type {
    if b.is_no_abs() {
        let rho = crate::substitute::raise_s(&mut tc.st.terms, 1);
        crate::substitute::apply_subst_type(&mut tc.st.terms, Tier::Scratch, rho, b.body)
    } else {
        b.body
    }
}

/* -------------------------------------------------------------------------- */
/* Literals                                                                   */
/* -------------------------------------------------------------------------- */

/// `litType`.
///
/// ```haskell
/// litType = \case
///   LitNat n    -> do _ <- primZero; when (n > 0) $ void primSuc; el <$> primNat
///   LitWord64 _ -> el <$> primWord64
///   LitFloat _  -> el <$> primFloat
///   LitChar _   -> el <$> primChar
///   LitString _ -> el <$> primString
///   LitQName _  -> el <$> primQName
///   LitMeta _ _ -> el <$> primAgdaMeta
///   where el t = El (mkType 0) t
/// ```
///
/// # Deviation from the Haskell original
///
/// * **The `BUILTIN` table is asked first, and the path scan is the
///   fallback.**  Each `prim*` above is `getBuiltin`, so the table is the
///   whole of upstream's answer; this used to be the other way round — a
///   linear scan of the `QName` intern table for the *fully qualified path*
///   `Agda.Builtin.Char.Char` — because `rules::builtin`'s table had no row
///   for `CHAR`, `STRING`, `FLOAT`, `WORD64`, `QNAME` or `AGDAMETA` to ask.
///   It has now, so the question is asked properly: a `{-# BUILTIN CHAR C #-}`
///   makes `'a' : C` whatever module `C` lives in, which is what the pragma
///   means and what the path scan could not express.
///
///   The scan is kept *after* it for `Agda.Builtin.Reflection`'s `Name` and
///   `Meta`, whose rows are still unported, and for any module that reaches a
///   literal with the pragma not yet run.  It is the laxer of the two — it
///   will find a `Agda.Builtin.Char.Char` that no pragma ever bound — so it
///   goes second and is a documented over-accept rather than the answer.
/// * **`primZero`/`primSuc` are not demanded for `LitNat`.**  Upstream raises
///   `NoBindingForBuiltin` if either is missing; `bind_builtin_data` binds both
///   from `NATURAL`, so the demand can only ever reject, and rejecting more
///   than upstream for a reason that cannot arise is not worth the arm.
pub fn lit_type(tc: &mut Tc<'_>, l: &Literal) -> TCM<Type> {
    use agda_syntax::builtin::BuiltinId as B;
    let builtin = match l {
        Literal::LitNat(_) => Some(B::BuiltinNat),
        Literal::LitWord64(_) => Some(B::BuiltinWord64),
        Literal::LitFloat(_) => Some(B::BuiltinFloat),
        Literal::LitChar(_) => Some(B::BuiltinChar),
        Literal::LitString(_) => Some(B::BuiltinString),
        Literal::LitQName(_) => Some(B::BuiltinQName),
        Literal::LitMeta(_) => Some(B::BuiltinAgdaMeta),
    };
    // `el t = El (mkType 0) t`.
    if let Some(term) = builtin.and_then(|b| crate::monad::builtin::get_builtin(tc, b)) {
        let l0 = tc.st.terms.closed_level(Tier::Scratch, 0);
        let sort = tc
            .st
            .terms
            .univ_sort(Tier::Scratch, crate::syntax_internal::Univ::UType, l0);
        return Ok(Type { sort, term });
    }
    let path: &[&str] = match l {
        Literal::LitNat(_) => &["Agda", "Builtin", "Nat", "Nat"],
        Literal::LitWord64(_) => &["Agda", "Builtin", "Word", "Word64"],
        Literal::LitFloat(_) => &["Agda", "Builtin", "Float", "Float"],
        Literal::LitChar(_) => &["Agda", "Builtin", "Char", "Char"],
        Literal::LitString(_) => &["Agda", "Builtin", "String", "String"],
        Literal::LitQName(_) => &["Agda", "Builtin", "Reflection", "Name"],
        Literal::LitMeta(_) => &["Agda", "Builtin", "Reflection", "Meta"],
    };
    let Some(q) = lookup_qname_by_path(tc, path) else {
        // Unbound in the builtin table and no `Agda.Builtin` module to scan:
        // upstream's `primZero` (for a natural number, asked first,
        // `Monad/Builtin.hs:105`) or `primWord64`/`primFloat`/`primChar`/
        // `primString` raises `NoBindingForBuiltin` (`Fail/NoBindingForBuiltin`:
        // `foo = 42` with nothing imported).  `Name` and `Meta`, whose
        // builtin rows are unported, stay refusals.
        let missing = match l {
            Literal::LitNat(_) => Some(B::BuiltinZero),
            Literal::LitWord64(_) => Some(B::BuiltinWord64),
            Literal::LitFloat(_) => Some(B::BuiltinFloat),
            Literal::LitChar(_) => Some(B::BuiltinChar),
            Literal::LitString(_) => Some(B::BuiltinString),
            Literal::LitQName(_) | Literal::LitMeta(_) => None,
        };
        if let Some(b) = missing {
            crate::monad::builtin::get_builtin_(tc, b)?;
        }
        return Err(TCErr::NotImplemented(
            "literal type: the BUILTIN table (Monad/Builtin.hs) is unported",
        ));
    };
    let Some(d) = tc.st.def_id(q).and_then(|d| tc.st.definition(d)) else {
        return Err(TCErr::NotImplemented(
            "literal type: the BUILTIN name is not in the signature",
        ));
    };
    let ty = d.ty.get();
    // The type is closed, but the sort annotation must still be the one the
    // definition carries.
    let term = tc.st.terms.def(Tier::Scratch, q, &[]);
    Ok(Type {
        sort: ty.sort,
        term,
    })
}

/// Find an interned `QName` by its fully qualified path.
fn lookup_qname_by_path(
    tc: &Tc<'_>,
    path: &[&str],
) -> Option<crate::syntax_internal::QNameId> {
    let (base, modules) = path.split_last()?;
    tc.st
        .terms
        .qnames()
        .iter()
        .find(|(_, q)| {
            q.name.canonical.to_raw_name() == *base
                && q.module_name.to_list().len() == modules.len()
                && q.module_name
                    .to_list()
                    .iter()
                    .zip(modules)
                    .all(|(n, m)| n.canonical.to_raw_name() == **m)
        })
        .map(|(id, _)| id)
}

/// `checkLiteral`.
pub fn check_literal(tc: &mut Tc<'_>, l: &Literal, t: Type) -> TCM<TermId> {
    // Literal overloading happens in the scope checker
    // (`agda_syntax::translation::concrete_to_abstract::to_abstract_literal`,
    // `ConcreteToAbstract.hs:879`): a negative literal there becomes
    // `fromNeg |n|` or `NoBindingForBuiltin`, so a negative `LitNat` never
    // reaches here from source.  Typing one at `Nat` anyway is the wrong
    // accept `-1 : Nat` once was (`Fail/NegativeIntegerLiteral`); refuse if
    // one ever does arrive.
    if let Literal::LitNat(n) = l {
        if n.sign() == num_bigint::Sign::Minus {
            return Err(crate::monad::base::TCErr::NotImplemented(
                "a negative natural-number literal reached checkLiteral; the scope checker \
                 should have made it fromNeg (ConcreteToAbstract.hs:882)",
            ));
        }
    }
    let t2 = lit_type(tc, l)?;
    let li = tc.st.terms.intern_literal(l.clone());
    let v = tc.st.terms.lit(Tier::Scratch, li);
    crate::conversion::coerce(tc, Comparison::CmpEq, v, t2, t)
}

/* -------------------------------------------------------------------------- */
/* quote                                                                      */
/* -------------------------------------------------------------------------- */

/// `quote x`: the `A.Quote` half of `checkExpr'`'s `A.App` arm
/// (`Rules/Term.hs:1531`).
///
/// ```haskell
/// if visible ai then do
///   x  <- quotedName $ namedThing e
///   ty <- qNameType
///   coerce cmp (quoteName x) ty t
/// else typeError $ CannotQuote CannotQuoteHidden
/// ```
///
/// `quoteName x = Lit (LitQName x)` (`Quote.hs:352`) and
/// `qNameType = El (mkType 0) <$> primQName`, so the whole of this is
/// [`check_literal`] on a `LitQName` — which is why it delegates rather than
/// rebuilding the three lines.  The one difference is the `Comparison`:
/// `checkLiteral` hard-codes `CmpEq` and this passes `cmp` on, as upstream
/// does at each of the two call sites.
///
/// # Soundness
///
/// This is the *quotation* half of reflection and it installs nothing: the
/// result is a closed `Lit` whose type is whatever `QNAME` is bound to, and
/// the only thing that reaches the signature is the `QName` the scope checker
/// already resolved.  The dangerous half is `unquote`, which takes a
/// user-supplied term representation and makes it a definition; it is still
/// refused, in `rules::application` and in `check_expr_body` above, and
/// nothing here moves it closer to being accepted.  In particular this
/// function never constructs a `Def`, never calls `add_constant`, and never
/// produces a term that has not been through [`crate::conversion::coerce`]
/// against the expected type — so a `quote` at the wrong type is an ordinary
/// conversion failure, which is what `scripts/quote-oracle.sh`'s `Rej` rows
/// pin.
///
/// # The over-applied case, measured rather than argued
///
/// Upstream's arm is on `A.App i q (Arg ai e)` — a **one-argument**
/// application — so `quote a b`, which is `A.App (A.App Quote a) b`, does not
/// match it: the outer application's head is an `A.App`, not an `A.Quote`.
/// Upstream then falls through to `checkApplication` with `A.Quote` as the
/// head and reports `CannotQuote.Nothing`.
///
/// This port reaches the same tag by the same route: neither of the two
/// guarded `A.App` arms matches, the `_` arm runs `app_view_m`, and the head
/// `A.Quote` is checked by the bare-`Quote` arm above.  Measured on
/// `t : Name; t = quote a b` — `agda` 2.9.0 and this build both exit 42 with
/// `[CannotQuote.Nothing]`.  Nothing here special-cases it; it falls out.
fn check_quote(
    tc: &mut Tc<'_>,
    cmp: Comparison,
    app: &a::expr::App,
    t: Type,
) -> TCM<TermId> {
    use agda_syntax::abstract_syntax::{CannotQuote, QuotedName};
    let cannot = |tc: &mut Tc<'_>, w: CannotQuote| {
        crate::rules::type_error(tc, crate::monad::base::TypeError::CannotQuote(w))
    };
    if common::not_visible(&app.arg.info.hiding) {
        return cannot(tc, CannotQuote::Hidden);
    }
    match app.arg.thing.thing.quoted_name() {
        QuotedName::Name(q) => {
            let l = Literal::LitQName(Box::new(q.clone()));
            let t2 = lit_type(tc, &l)?;
            // `x` with the spelling written here (`Terms::lit_qname`).
            let qi = tc.st.terms.intern_qname(q.clone());
            let li = tc.st.terms.lit_qname(qi);
            let v = tc.st.terms.lit(Tier::Scratch, li);
            crate::conversion::coerce(tc, cmp, v, t2, t)
        }
        QuotedName::Ambiguous => cannot(tc, CannotQuote::Ambiguous),
        QuotedName::NotAName => cannot(tc, CannotQuote::Expression),
    }
}

/// `doQuoteTerm` (`Rules/Term.hs:1686`):
///
/// ```haskell
/// doQuoteTerm cmp et t = do
///   et'       <- etaContract =<< instantiateFull et
///   quoteMetas <- optQuoteMetas <$> pragmaOptions
///   let metas = allMetasList et'
///   if quoteMetas || null metas then do
///     q  <- quoteTerm et'
///     ty <- el primAgdaTerm
///     coerce cmp q ty t
///   else
///     postponeTypeCheckingProblem (DoQuoteTerm cmp et t) $ unblockOnAllMetas $ Set.fromList metas
/// ```
///
/// `--quote-metas` is not supported. The postponement is upstream's: a
/// `DoQuoteTerm` problem unblocked on all of `et'`'s metas
/// (`unblockOnAllMetas`), resumed through
/// [`crate::rules::check_type_checking_problem`] by running this again on
/// the original `et`. The *decision* to quote looks only at the positions
/// the kit reads (`has_metas_read_by_quote`); see there for why a meta that
/// occurs only in a sort annotation does not change the result.
pub(crate) fn do_quote_term(
    tc: &mut Tc<'_>,
    cmp: Comparison,
    et0: TermId,
    t: Type,
) -> TCM<TermId> {
    let et = crate::generalize::instantiate_full(tc, et0)?;
    let et = crate::reflection::eta::eta_contract(tc, et)?;
    // An `&Terms` walk: force what it reaches.
    tc.st.terms.force_deep(et);
    if crate::reflection::quote::has_metas_read_by_quote(tc, et) {
        let mut metas = Vec::new();
        crate::meta_vars::all_metas_in(tc, et, &mut metas);
        let blocker = crate::syntax_internal::Blocker::all(
            metas.into_iter().map(crate::syntax_internal::Blocker::UnblockOnMeta),
        );
        let term = tc.st.terms.promote(et0);
        let ty = tc.st.terms.promote_ty(t);
        return crate::rules::postpone_type_checking_problem(
            tc,
            crate::monad::state::TypeCheckingProblem::DoQuoteTerm { cmp, term, ty },
            blocker,
        );
    }
    let q = crate::reflection::quote::quote_term(tc, et)?;
    let term = crate::monad::builtin::get_builtin_(tc.st, agda_syntax::builtin::BuiltinId::BuiltinAgdaTerm)?;
    let l0 = tc.st.terms.closed_level(Tier::Scratch, 0);
    let sort = tc
        .st
        .terms
        .univ_sort(Tier::Scratch, crate::syntax_internal::Univ::UType, l0);
    crate::conversion::coerce(tc, cmp, q, Type { sort, term }, t)
}

/* -------------------------------------------------------------------------- */
/* Metas                                                                      */
/* -------------------------------------------------------------------------- */

/// `checkMeta` / `checkUnderscore`: `_` and `?` at a known type.
pub fn check_meta(
    tc: &mut Tc<'_>,
    i: &agda_syntax::info::MetaInfo,
    cmp: Comparison,
    t: Type,
) -> TCM<TermId> {
    check_meta_(tc, i, cmp, t, true).map(|(_, v)| v)
}

/// [`check_meta`], also reporting the [`MetaId`] the fresh arm created.
///
/// Upstream's `checkMeta` is parameterised over the `new` that makes the meta
/// (`checkMeta :: (Comparison -> Type -> TCM (MetaId, Term)) -> …`) precisely
/// so that `checkQuestionMark` can take the `MetaId` and hand it to
/// `connectInteractionPoint`; this is that parameterisation, flattened,
/// because `newValueMeta` is the only `new` the port has.
///
/// `None` means the meta was not created here — the `metaNumber` arm, which
/// re-checks a meta that already exists and so has nothing to connect.
fn check_meta_(
    tc: &mut Tc<'_>,
    i: &agda_syntax::info::MetaInfo,
    cmp: Comparison,
    t: Type,
    // `checkUnderscore`'s `newValueMeta` eta-expands (`etaExpandMetaSafe`);
    // `checkQuestionMark`'s `newQuestionMark` uses `newValueMeta'`, which
    // does not.
    eta: bool,
) -> TCM<(Option<agda_syntax::common::MetaId>, TermId)> {
    match i.number {
        // A fresh meta.
        None => {
            // `unlessNull (A.metaScope i) setScope` (`Rules/Term.hs:1781`).
            if !i.scope.is_null() {
                set_scope(tc, &i.scope);
            }
            // `checkUnderscore i = checkMeta i (newValueMetaOfKind i …)`
            // (`Rules/Term.hs:1755`, `MetaVars.hs:288`):
            //
            // ```haskell
            // newValueMetaOfKind info = case A.metaKind info of
            //   UnificationMeta -> newValueMeta
            //   InstanceMeta -> \ _run _cmp -> newInstanceMeta (A.metaNameSuggestion info)
            // ```
            //
            // An `InstanceMeta` underscore is what `patternToExpr` makes of an
            // absurd pattern in instance position (issue #7176): a pattern
            // synonym `c {{ () }}` used as an expression is `c {{ _ }}` with
            // the `_` solved by instance search.  `checkQuestionMark` (the
            // `!eta` caller) uses `newValueMeta'` whatever the kind.
            let (m, v) = if eta && i.kind == agda_syntax::info::MetaKind::InstanceMeta {
                crate::meta_vars::new_instance_meta(tc, t)?
            } else if eta {
                crate::meta_vars::new_value_meta_eta(tc, t)?
            } else {
                crate::meta_vars::new_value_meta(tc, t)?
            };
            if let Some(s) = i.suggestion {
                tc.st.set_meta_aux(
                    m,
                    crate::monad::state::MetaAux {
                        permutation: None,
                        name_suggestion: Some(s),
                    },
                );
            }
            Ok((Some(m), v))
        }
        // Rechecking an existing meta.
        Some(x) => {
            let v = tc.st.terms.meta_v(Tier::Scratch, x, &[]);
            let t2 = crate::meta_vars::meta_type(tc, x)?;
            let v = crate::conversion::coerce(tc, cmp, v, t2, t)?;
            Ok((None, v))
        }
    }
}

/// `checkQuestionMark`: `?` at a known type, **connected to its interaction
/// point**.
///
/// ```haskell
/// checkQuestionMark new cmp t0 i ii = do
///   case A.metaNumber i of
///     Nothing -> do
///       (x, m) <- new cmp t0
///       connectInteractionPoint ii x
///       return m
///     Just x -> …
/// ```
///
/// The one line that matters is `connectInteractionPoint ii x`.  Without it
/// `?` is indistinguishable from `_`: `checkSolvedMetas` still sees an open
/// meta and objects, but only if the elaborator *reached* the hole, and
/// `getInteractionMetas` — which is what `[UnsolvedInteractionMetas]` and the
/// editor's goal list are both computed from — sees nothing at all.  This
/// port had exactly that gap, and `agda/test/interaction/Issue1073`,
/// `Issue1266whyInScope` and `Issue3033` type checked clean here while `agda`
/// 2.9.0 exits 42 on all three.
pub fn check_question_mark(
    tc: &mut Tc<'_>,
    q: &a::expr::QuestionMark,
    cmp: Comparison,
    t: Type,
) -> TCM<TermId> {
    // `newQuestionMark'`'s "existing meta" case (`MetaVars.hs:432`): the same
    // `?` checked a second time — the shared type of `bar baz : Foo ? → Bar`,
    // say — reuses the meta its interaction point already has, applied to the
    // variables of the current context that correspond to the meta's own,
    // instead of making a second meta that would be left open and orphaned
    // (`test/interaction/Issue717`).
    if q.info.number.is_none() && q.id.0 >= 0 {
        let ii = crate::monad::state::InteractionId(q.id.0 as u32);
        let existing = tc
            .st
            .interaction_points()
            .find(|(i, _)| *i == ii)
            .and_then(|(_, ip)| ip.meta);
        if let Some(x) = existing {
            if let Some(v) = reuse_question_mark(tc, x)? {
                if !i_scope_empty(&q.info) {
                    set_scope(tc, &q.info.scope);
                }
                return Ok(v);
            }
        }
    }
    let (m, v) = check_meta_(tc, &q.info, cmp, t, false)?;
    if let Some(m) = m {
        // `connectInteractionPoint`, which also records `ipClause`.
        crate::meta_vars::connect_interaction_point(tc, q.id, m);
    }
    Ok(v)
}

fn i_scope_empty(i: &agda_syntax::info::MetaInfo) -> bool {
    i.scope.is_null()
}

/// The "existing meta" half of `newQuestionMark'`, for a context with no
/// record variable: the meta's creation context Γ must be the outer part of
/// the current context Δ (compared by name, as upstream does — "a bit
/// hazardous"), and the meta is applied to Δ's copies of Γ's variables.
///
/// The record-variable case (Δ = Γ₀, r, Γ₁ with Γ holding the fields) is
/// ported below.  `None` where upstream has `__IMPOSSIBLE__` (the contexts do
/// not relate as expected) and for a meta with a permutation: the caller
/// then makes a fresh meta, which leaves the first one open beside the new
/// one.  That changes no verdict (an open meta is refused or, under
/// `--allow-unsolved-metas`, excused, either way) and only shows up as an
/// extra unsolved meta.
fn reuse_question_mark(
    tc: &mut Tc<'_>,
    x: agda_syntax::common::MetaId,
) -> TCM<Option<TermId>> {
    let mv = tc.st.meta(x).clone();
    if tc
        .st
        .meta_aux(mv.aux)
        .is_some_and(|a| a.permutation.is_some())
    {
        return Ok(None);
    }
    // Innermost first, as `contextNames'` lists them.
    let gamma = tc.st.contexts.entries(mv.info.context);
    let here = tc.intern_context();
    let delta = tc.st.contexts.entries(here);
    let glen = gamma.len();
    let dlen = delta.len();
    // `List.findIndex nameIsRecordName dxs`.  This port marks the record
    // variable on its domain (`Origin::RecordSelf`, `rules::record`).
    let record_var = delta.iter().position(|d| {
        let info = tc.st.terms.dom(d.dom).info;
        matches!(tc.st.terms.arg_info(info).origin, common::Origin::RecordSelf)
    });
    // `rev_args`, innermost first.
    let suffix = glen <= dlen
        && gamma
            .iter()
            .zip(&delta[dlen - glen..])
            .all(|(g, d)| g.name == d.name);
    let rev_args: Vec<TermId> = match record_var {
        // "Case: no record variable in the context.  Test whether Δ is an
        // extension of Γ."  Also taken when Δ extends Γ although it has a
        // record variable (Γ was made under the same variable, or is Γ₀
        // alone): upstream's record case gives the same arguments for Γ₀,
        // and has no answer for a Γ that holds the variable itself.
        _ if suffix => {
            // `map var [dlen - glen .. dlen - 1]`.
            (dlen - glen..dlen)
                .map(|i| tc.st.terms.var(Tier::Scratch, i as u32, &[]))
                .collect()
        }
        // "Case: record variable in the context" (`MetaVars.hs:486-541`).
        // "When checking a record declaration (e.g. Σ), creation context Γ
        // might be of the forms Γ₀,Γ₁ or Γ₀,fst,Γ₁ or Γ₀,fst,snd,Γ₁ whereas
        // Δ is of the form Γ₀,r,Γ₁,{Δ₂} for record variable r."  A
        // definition between two fields is checked once as a `let` of the
        // field telescope and once in the record module, and its `?` must
        // be one meta (`Succeed/Issue2257b`: the second check used to make
        // a second meta, left open beside the first).  Upstream's
        // `__IMPOSSIBLE__`s are `None` here: a fresh meta, as before.
        None => return Ok(None),
        Some(k) => {
            let g0len = dlen - k - 1;
            // `findOverlap (take' k dys) gys`: the least `d2len` such that
            // `drop d2len (take k dys)` is a prefix of `gys`.
            let Some(d2len) = (0..=k).find(|&i| {
                k - i <= glen
                    && delta[i..k].iter().zip(gamma.iter()).all(|(d, g)| d.name == g.name)
            }) else {
                return Ok(None);
            };
            let g1len = k - d2len;
            // "The Γ₀ part should match."
            if glen < g0len
                || !gamma[glen - g0len..]
                    .iter()
                    .zip(&delta[k + 1..])
                    .all(|(g, d)| g.name == d.name)
            {
                return Ok(None);
            }
            // `(vs1, v : vs0) = splitAt' g1len $ map' var [d2len..dlen-1]`.
            let var = |tc: &mut Tc<'_>, i: usize| tc.st.terms.var(Tier::Scratch, i as u32, &[]);
            let mut out: Vec<TermId> = (d2len..k).map(|i| var(tc, i)).collect();
            // `numFields = glen - g1len - g0len`.
            let num_fields = glen.saturating_sub(g1len + g0len);
            if glen < g1len + g0len {
                return Ok(None);
            }
            if num_fields > 0 {
                // `getRecordTypeFields t` at the record variable's type,
                // which a record declaration builds as `Def r pars`.
                let rty = tc.st.terms.dom(delta[k].dom).value;
                let Term::Def(r, _) = tc.st.terms.view(rty) else {
                    return Ok(None);
                };
                let fields: Vec<crate::syntax_internal::QNameId> = match crate::opacity::visible_defn(tc.st, &tc.env, r) {
                    Some(Defn::Record(rd)) => rd.fields.iter().map(|f| f.thing).collect(),
                    _ => return Ok(None),
                };
                if fields.len() < num_fields {
                    return Ok(None);
                }
                // `fs <- reverse . take' numFields`; `gfs = take' numFields
                // (drop g1len gxs)`; compared by concrete name.
                for (j, f) in fields[..num_fields].iter().rev().enumerate() {
                    let fname = tc.st.terms.qname(*f).name.to_arg_name();
                    if agda_utils::resolve(gamma[g1len + j].name) != fname {
                        return Ok(None);
                    }
                    // `v `applyE` [Proj ProjSystem x]`.
                    let p = tc.st.terms.var(
                        Tier::Scratch,
                        k as u32,
                        &[crate::syntax_internal::Elim::Proj(common::ProjOrigin::ProjSystem, *f)],
                    );
                    out.push(p);
                }
            }
            out.extend((k + 1..dlen).map(|i| var(tc, i)));
            out
        }
    };
    if rev_args.len() != glen {
        return Ok(None);
    }
    // "Use ArgInfo from Γ": `zipWith' (<$) (reverse rev_args) $ contextArgs
    // gamma`, outermost first.
    let args: Vec<crate::syntax_internal::Elim> = rev_args
        .iter()
        .zip(gamma.iter())
        .rev()
        .map(|(v, g)| crate::syntax_internal::Elim::Apply(tc.st.terms.dom(g.dom).info, *v))
        .collect();
    Ok(Some(tc.st.terms.meta_v(Tier::Scratch, x, &args)))
}

/* -------------------------------------------------------------------------- */
/* Arguments                                                                  */
/* -------------------------------------------------------------------------- */

/// `checkNamedArg`.
pub fn check_named_arg(
    tc: &mut Tc<'_>,
    arg: &NamedArg<a::Expr>,
    t: Type,
) -> TCM<TermId> {
    check_named_arg_labelled(tc, arg, t, None)
}

/// [`check_named_arg`] for an argument whose domain is labelled `dname`
/// (`checkArgumentsE'`'s `nameOf e <|> dname`).
pub fn check_named_arg_labelled(
    tc: &mut Tc<'_>,
    arg: &NamedArg<a::Expr>,
    t: Type,
    dname: Option<agda_utils::Symbol>,
) -> TCM<TermId> {
    // `traceCall (CheckExprCall CmpLeq e t0)`: the argument's range.
    let r = agda_syntax::position::HasRange::range(&arg.thing.thing);
    hl_call(tc, &arg.thing.thing, |tc| tc.with_display_range(&r, |tc| check_named_arg_(tc, arg, t, dname)))
}

fn check_named_arg_(
    tc: &mut Tc<'_>,
    arg: &NamedArg<a::Expr>,
    t: Type,
    dname: Option<agda_utils::Symbol>,
) -> TCM<TermId> {
    let e0 = &arg.thing.thing;
    // Ulf, #2172: an explicitly written `_` or `?` in argument position is
    // always solved by unification, whatever the domain's hiding says.
    //
    // `if not $ isHole e then checkExpr e t0 else localScope $ do scopedExpr
    // e >>= …`: a non-hole goes to `checkExpr` *with* its annotation, so
    // that `checkExpr'` installs its scope; a hole's scope is installed and
    // then restored (`localScope`).
    match scoped_expr(e0) {
        e @ (a::Expr::Underscore(_) | a::Expr::QuestionMark(_)) => {
            let saved = save_scope(tc);
            let _ = scoped_expr_set(tc, e0);
            let r = match e {
                a::Expr::Underscore(i) => {
                    // `checkU i = checkMeta i (newMetaArg (A.metaKind i) info x) CmpLeq t0`
                    // (`Rules/Term.hs:1876`), and `newMetaArg`'s
                    //
                    //   prp <- runBlocked $ isPropM a
                    //   let irrelevantIfProp = applyWhen (prp == Right True) $ applyRelevanceToContext irrelevant
                    //
                    // (`Implicit.hs:176-179`): a written `_` at a `Prop` type is
                    // an *irrelevant* meta, the only kind `compareIrrelevant`
                    // mines a solution for (as `application::inserted_meta`
                    // does for an inserted one).
                    let prop = match crate::conversion::sorts::reduce_sort(tc, t.sort)? {
                        crate::syntax_internal::Blocked::NotBlocked(_, s) => {
                            tc.st.terms.view_sort(s).is_prop()
                        }
                        crate::syntax_internal::Blocked::Blocked(..) => false,
                    };
                    let (m, v) = if prop {
                        let mut md = common::unit_modality();
                        md.relevance = common::irrelevant();
                        crate::rules::modality::apply_modality_to_context(tc, &md, |tc| {
                            check_meta_(tc, i, Comparison::CmpLeq, t, true)
                        })?
                    } else {
                        check_meta_(tc, i, Comparison::CmpLeq, t, true)?
                    };
                    // `newMetaArg (A.metaKind i) x`, `x = bareNameWithDefault "" e0`
                    // (`Rules/Term.hs:1864,1876`, `Implicit.hs:180`): the meta is
                    // named after the argument's label.  `setMetaNameSuggestion`
                    // ignores "" and "_".  Recorded for printing only, as
                    // `application::inserted_meta` does: `MetaAux`'s suggestion
                    // (which `checkMeta`'s own `metaNameSuggestion` sets, and
                    // which wins) feeds generalisation, and an interaction load
                    // must check exactly what a batch run checks.
                    let x = arg.thing.name.as_ref().map(|n| n.thing.thing).or(dname);
                    if let (Some(m), Some(x)) = (m, x) {
                        tc.st.suggest_meta_name(m, x, false);
                    }
                    Ok(v)
                }
                a::Expr::QuestionMark(q) => {
                    let v = check_question_mark(tc, q, Comparison::CmpLeq, t)?;
                    // `checkQuestionMark (newInteractionMetaArg info x)`
                    // (`Rules/Term.hs:1877`): the hole's meta is named after
                    // the argument's label, as `checkU` names an `_`'s (a
                    // `?` has no `metaNameSuggestion` of its own to override
                    // it).  Printing only, as above.
                    let x = arg.thing.name.as_ref().map(|n| n.thing.thing).or(dname);
                    if let (crate::syntax_internal::Term::MetaV(m, _), Some(x)) =
                        (tc.st.terms.view(v), x)
                    {
                        tc.st.suggest_meta_name(m, x, true);
                    }
                    Ok(v)
                }
                _ => unreachable!(),
            };
            restore_scope(tc, saved);
            r
        }
        _ => check_expr(tc, e0, t),
    }
}

/* -------------------------------------------------------------------------- */
/* checkExpr                                                                  */
/* -------------------------------------------------------------------------- */

/// `checkExpr`.
pub fn check_expr(tc: &mut Tc<'_>, e: &a::Expr, t: Type) -> TCM<TermId> {
    check_expr_cmp(tc, Comparison::CmpLeq, e, t)
}

/// `checkExpr'`.
pub fn check_expr_cmp(
    tc: &mut Tc<'_>,
    cmp: Comparison,
    e0: &a::Expr,
    t: Type,
) -> TCM<TermId> {
    // `traceCall (CheckExprCall cmp e t)`: the range is the expression's.
    let r = agda_syntax::position::HasRange::range(e0);
    // `doExpandLast` (`Rules/Term.hs:1500`, `Monad/Env.hs:68`): every
    // `checkExpr'` restores `ExpandLast`, unless it is `ReallyDontExpandLast`.
    // Without it a `checkDontExpandLast` (an alias `x : _; x = e`) would leak
    // `DontExpandLast` into every subexpression of `e`, and
    // `tryInsertHiddenLambda` would never fire inside it.
    // (The environment is only copied when there is something to reset.)
    let reset = !tc.env.flags.expand_last() && !tc.env.flags.really_dont_expand_last();
    let cr = crate::monad::base::CallRange::of(r.clone());
    tc.with_display_range_only(&r, |tc| {
        crate::error_pretty::trace_check_expr(
            tc,
            e0,
            t,
            cr,
            |tc| {
                local_scope(tc, |tc| {
                    if reset {
                        tc.scoped(
                            |env| env.flags.set_expand_last(true),
                            |tc| check_expr_cmp_body(tc, cmp, e0, t),
                        )
                    } else {
                        check_expr_cmp_body(tc, cmp, e0, t)
                    }
                })
            },
        )
    })
}

/// `checkExpr'` under its `traceCall`/`doExpandLast`.
fn check_expr_cmp_body(
    tc: &mut Tc<'_>,
    cmp: Comparison,
    e0: &a::Expr,
    t: Type,
) -> TCM<TermId> {
    // `e <- scopedExpr e` (`Rules/Term.hs:1512`).
    let e = scoped_expr_set(tc, e0);
    // Upstream reduces the type here *only* to decide whether to insert a
    // hidden lambda; issue #4125 says not to use the reduced type for
    // anything else.
    let t_red = crate::reduce::whnf(tc, t.term)?;
    let t_reduced = Type {
        sort: t.sort,
        term: t_red.ignore(),
    };
    // ```haskell
    // irrelevantIfProp <- runBlocked (isPropM t) >>= \case
    //   Right True  -> do
    //     let mod = unitModality { modRelevance = irrelevant }
    //     return $! fmap dontCare . applyModalityToContext mod
    //   _ -> return id
    // irrelevantIfProp $ tryInsertHiddenLambda e tReduced $ case e of …
    // ```
    // (`Rules/Term.hs:1514-1520`).  A term of a `Prop` type is checked with
    // the irrelevant variables usable and comes back as `DontCare v`, which
    // is what prints it as `_` (`test/interaction/Issue3337`: `λ x → box
    // _`).  A blocked sort is not `Right True`: no change.
    let prop = match crate::conversion::sorts::reduce_sort(tc, t.sort)? {
        crate::syntax_internal::Blocked::NotBlocked(_, s) => tc.st.terms.view_sort(s).is_prop(),
        crate::syntax_internal::Blocked::Blocked(..) => false,
    };
    // `unfoldInlined =<< …` (`Rules/Term.hs:1500`).
    let v = if prop {
        let mut m = common::unit_modality();
        m.relevance = common::irrelevant();
        let v = crate::rules::modality::apply_modality_to_context(tc, &m, |tc| {
            try_insert_hidden_lambda(tc, cmp, e, t, t_reduced)
        })?;
        // `dontCare`: do not double-wrap.
        match tc.st.terms.view(v) {
            Term::DontCare(_) => v,
            _ => tc.st.terms.dont_care(Tier::Scratch, v),
        }
    } else {
        try_insert_hidden_lambda(tc, cmp, e, t, t_reduced)?
    };
    unfold_inlined(tc, v)
}

/// `checkDontExpandLast` (`Rules/Term.hs:1924`): used to check aliases
/// `f = e`.  Switches off `ExpandLast` for the top-level application only —
/// the head and arguments go to `checkApplication` directly, bypassing
/// `checkExpr'` and so its `doExpandLast`; every argument is then checked by
/// `checkExpr'`, which restores `ExpandLast`.  Anything else is plain
/// `checkExpr'`.
pub fn check_dont_expand_last(
    tc: &mut Tc<'_>,
    cmp: Comparison,
    e: &a::Expr,
    t: Type,
) -> TCM<TermId> {
    // `Application hd args <- appViewM e`.
    let (hd, args) = app_view_m(tc, e)?;
    // `defOrVar`: `Var`, `Def'`, `Proj`, under any `ScopedExpr`.
    let def_or_var = matches!(
        scoped_expr(&hd),
        a::Expr::Var(_) | a::Expr::Def_(_) | a::Expr::Proj(_)
    );
    if !def_or_var {
        return check_expr_cmp(tc, cmp, e, t);
    }
    let args: Vec<&NamedArg<a::Expr>> = args.iter().map(AsRef::as_ref).collect();
    let r = agda_syntax::position::HasRange::range(e);
    // `traceCall (CheckExprCall cmp e t) $ localScope $ dontExpandLast $
    //  checkApplication cmp hd args e t`.
    let cr = crate::monad::base::CallRange::of(r.clone());
    tc.with_display_range_only(&r, |tc| {
        crate::error_pretty::trace_check_expr(
            tc,
            e,
            t,
            cr,
            |tc| {
                local_scope(tc, |tc| {
                    tc.scoped(
                        |env| env.flags.set_expand_last(false),
                        |tc| crate::rules::application::check_application(tc, cmp, &hd, &args, t),
                    )
                })
            },
        )
    })
}

/// `setOrigin Inserted info`: the `ArgInfo` of a lambda the checker inserted
/// (`insertHiddenLambdas`, `tryInsertHiddenLambda`'s `doInsert`), which the
/// printer drops (`lamView`'s #3238 rule).
fn set_origin_inserted(tc: &mut Tc<'_>, di: crate::syntax_internal::ArgInfoId) -> crate::syntax_internal::ArgInfoId {
    let mut info = tc.st.terms.arg_info(di).clone();
    info.origin = common::Origin::Inserted;
    tc.st.terms.intern_arg_info(info)
}

/// `tryInsertHiddenLambda`.
fn try_insert_hidden_lambda(
    tc: &mut Tc<'_>,
    cmp: Comparison,
    e: &a::Expr,
    t: Type,
    t_reduced: Type,
) -> TCM<TermId> {
    if let Term::Pi(d, cod) = tc.st.terms.view(t_reduced.term) {
        let di = tc.st.terms.dom(d).info;
        let h = tc.st.terms.arg_info(di).hiding;
        if common::not_visible(&h) && !hidden_lambda_or_hole(&h, e) {
            // #3019/#4170: do not insert implicits into the arguments of an
            // existing meta — unless the expression is definitely an
            // introduction, in which case skipping would dead-end.  Only
            // `ReallyDontExpandLast` stops it (`Rules/Term.hs:1638`); plain
            // `DontExpandLast` never reaches here, `doExpandLast` reset it.
            let proceed = if definitely_introduction(e) {
                true
            } else if tc.env.flags.really_dont_expand_last() {
                false
            } else {
                // "Andreas, 2017-01-19, issue #2412: We do not want to insert
                // a hidden lambda if A is possibly empty type of sizes"
                // (`Rules/Term.hs:1642`).  Upstream's `catchError` also wraps
                // `proceed`; here only the emptiness test falls back, and an
                // error checking the body propagates.
                let a = dom_type(tc, d);
                match crate::sized_types::is_size_type_reduced(tc, a)? {
                    Some(crate::sized_types::BoundedSize::BoundedLt(u)) => {
                        match crate::reduce::whnf(tc, u)? {
                            crate::syntax_internal::Blocked::Blocked(..) => false,
                            crate::syntax_internal::Blocked::NotBlocked(_, v) => {
                                let v = tc.st.terms.force(v);
                                if matches!(tc.st.terms.view(v), Term::MetaV(..)) {
                                    false
                                } else {
                                    match crate::sized_types::check_size_never_zero(tc, v) {
                                        Ok(b) => b,
                                        Err(err) if err.is_refusal() => return Err(err),
                                        Err(_) => false,
                                    }
                                }
                            }
                        }
                    }
                    _ => true,
                }
            };
            if proceed {
                // `doInsert` checks `A.Lam … (domainFree info x) e` against
                // the type, i.e. `checkLambda`'s `useTargetType`, whose first
                // check is "Issue 1523: Ensure we are not stepping under a
                // possibly non-existing size": `checkSizeLtSat $ unEl a`
                // (`Rules/Term.hs:671`).  The rest of `useTargetType` is
                // trivial for an inserted binder (same hiding, no
                // annotation).
                let a = dom_type(tc, d);
                crate::sized_types::check_size_lt_sat(tc, a.term)?;
                let name = cod.name;
                let cod_ty = body_of(tc, cod);
                let v = add_context_var(tc, None, CxEntry { name, dom: d }, |tc| {
                    check_expr_cmp(tc, cmp, e, cod_ty)
                })?;
                let li = set_origin_inserted(tc, di);
                return Ok(tc.st.terms.lam(Tier::Scratch, li, Abs::abs(name, v)));
            }
        }
    }
    check_expr_body(tc, cmp, e, t)
}

/// `checkAbsurdLambda cmp i h e t` (`Rules/Term.hs:867`), inside its
/// `setRunTimeModeUnlessInHardCompileTimeMode` (the caller's
/// [`crate::rules::def::set_run_time_mode`]).
///
/// ```haskell
/// t <- instantiateFull t
/// ifBlocked t (\ blocker t' -> postponeTypeCheckingProblem (CheckExpr cmp e t') blocker) $ \ _ t' -> do
///   case unEl t' of
///     Pi dom@(unDom -> a) b -> do
///       if not (sameHiding h info') then typeError $ WrongHidingInLambda t'
///       else blockTerm t' $ do
///         ensureEmptyType (getRange i) a
///         aux <- makeAbsurdLambda (getRange i) dom b
///         Def aux . map' Apply . teleArgs <$> getContextTelescope
///     _ -> typeError $ ShouldBePi t'
/// ```
///
/// `blockTerm` is the identity here. It turns the result into a guarded meta
/// only when the action leaves constraints, and [`crate::empty::ensure_empty_type`]
/// never does: where upstream would postpone an `IsEmpty` constraint, it
/// refuses.
///
/// This is deliberately not routed through the pattern-lambda checker:
/// `λ { () }` and `λ ()` differ upstream (the error tag of `λ {}` at an
/// explicit domain is `[WrongHidingInLambda]`, not an LHS error).
fn check_absurd_lambda(
    tc: &mut Tc<'_>,
    cmp: Comparison,
    r: &agda_syntax::position::Range,
    h: &Hiding,
    e: &a::Expr,
    t: Type,
) -> TCM<TermId> {
    let t = crate::generalize::instantiate_full_ty(tc, t)?;
    let tb = crate::reduce::whnf(tc, t.term)?;
    let t1 = Type {
        sort: t.sort,
        term: tb.clone().ignore(),
    };
    if let crate::syntax_internal::Blocked::Blocked(..) = tb {
        let expr = tc.st.exprs.intern(e);
        let ty = tc.st.terms.promote_ty(t1);
        return crate::rules::postpone_type_checking_problem_(
            tc,
            crate::monad::state::TypeCheckingProblem::CheckExpr { cmp, expr, ty },
        );
    }
    let Term::Pi(d, b) = tc.st.terms.view(t1.term) else {
        let ty = tc.st.terms.promote_ty(t1);
        return type_error(tc, TypeError::ShouldBePi(ty));
    };
    let dh = {
        let di = tc.st.terms.dom(d).info;
        tc.st.terms.arg_info(di).hiding
    };
    if !common::same_hiding(h, &dh) {
        return type_error(tc, TypeError::WrongHidingInLambda);
    }
    let a = dom_type(tc, d);
    // ```haskell
    // blockTerm t' $ do
    //   ensureEmptyType (getRange i) a
    //   aux <- makeAbsurdLambda (getRange i) dom b
    //   Def aux . map' Apply . teleArgs <$> getContextTelescope
    // ```
    //
    // `blockTerm` is a fresh problem plus `blockTermOnProblem`, as in
    // `conversion::coerce`.  When the domain's emptiness cannot be decided
    // yet, `ensure_empty_type` posts an `IsEmpty` constraint inside the
    // problem, and the caller gets a blocked meta that becomes `aux Γ` once
    // the constraint is discharged.  If it never is, the constraint is left
    // over and `rules::decl::check_solved` rejects.  (This replaces a
    // deviation that postponed the whole `CheckExpr` on a blocked domain;
    // `Cubical.Data.Empty.Properties`' `uninhabEquiv ¬a (λ ())` is the case
    // that needed it.)
    let mut out = None;
    let pid = crate::constraints::new_problem(tc, |tc| {
        // `ensureEmptyType (getRange i) a`.
        let r = tc.st.side.intern_range(r.clone());
        crate::empty::ensure_empty_type(tc, r, a)?;
        let aux = make_absurd_lambda(tc, d, b.name, t1)?;
        // "Andreas 2012-01-30: since aux is lifted to toplevel it needs to
        // be applied to the current telescope (issue 557)."
        let cxt = tc.context_telescope();
        let args = crate::telescope::tele_args(&mut tc.st.terms, Tier::Scratch, &cxt);
        out = Some(tc.st.terms.def(Tier::Scratch, aux, &args));
        Ok(())
    })?;
    let Some(v) = out else {
        return crate::monad::base::impossible();
    };
    crate::meta_vars::block_term_on_problem(tc, t1, v, pid)
}

/// `makeAbsurdLambda r a b` (`Rules/Term.hs:893`), with its `addConstant`'s
/// `abstract tel` over the context done by hand: `pi_ty` is `Pi a b`, the
/// whole type the lambda was checked against.
///
/// The definition is `.absurdlambda : Γ → Pi a b` with the single clause
/// `Γ, () ⊢ xs absurdP 0` and no body. `conversion::atom::both_absurd` keys on
/// exactly that name and that clause shape.
pub(crate) fn make_absurd_lambda(
    tc: &mut Tc<'_>,
    d: DomId,
    abs_name: Symbol,
    pi_ty: Type,
) -> TCM<crate::syntax_internal::QNameId> {
    use crate::monad::state::{FunctionData, FunctionFlags, Polarity};
    use crate::positivity::occurrence::Occurrence;
    use crate::syntax_internal::{
        Clause, ClauseRecursive, DBPatVar, PatOrigin, Pattern, PatternInfo, PatternInfoId,
    };

    // `aux <- qualify top <$> freshName_ (r, absurdLambdaName)`
    // (`absurdLambdaName = ".absurdlambda"`, `Monad/Base.hs:7233`).
    let aux = crate::generalize::fresh_qname(tc, ".absurdlambda");
    // `mod <- currentModality`; the definition is `setModality mod info`.
    let modality = tc.env.cold.modality.clone();
    let info: common::ArgInfo = {
        let di = tc.st.terms.dom(d).info;
        tc.st.terms.arg_info(di).clone()
    };

    // `abstract tel'` with `tel' = getContextTelescope`, on the type.
    let cxt = tc.context_telescope();
    let n = cxt.len();
    let closed = crate::telescope::tele_pi(&mut tc.st.terms, Tier::Scratch, &cxt, pi_ty);
    let closed = tc.st.terms.promote_ty(closed);

    // The clause, read back off the closed type so that its telescope and
    // return type are persistent: `clauseTel = Γ, (absurdPatternName : a)`
    // and `clauseType = absBody b`.
    let (mut tel, ret) = crate::telescope::tele_view_up_to(&mut tc.st.terms, n + 1, closed.get());
    if tel.len() != n + 1 {
        return crate::monad::base::impossible();
    }
    // `fmap (absurdPatternName,) a`: the entry is named `"()"`, not after
    // the Pi binder, and `getDefinition`/`quoteTerm` show it.
    if let Some(last) = tel.entries.last_mut() {
        last.name = agda_utils::intern("()");
    }
    let ret = tc.st.terms.promote_ty(ret).get();
    let m = n + 1;
    let mut pats: Vec<NamedArg<crate::syntax_internal::DeBruijnPattern>> = Vec::with_capacity(m);
    let mut hs: Vec<common::Arg<Symbol>> = Vec::with_capacity(m);
    // `abstract tel` on a clause: `namedTelVars m tel ++ ps`.
    for (j, e) in tel.entries.iter().take(n).enumerate() {
        let ei: common::ArgInfo = tc.st.terms.arg_info(tc.st.terms.dom(e.dom).info).clone();
        let p = Pattern::VarP(
            PatternInfoId::DEFAULT,
            DBPatVar {
                name: e.name,
                index: (m - 1 - j) as u32,
            },
        );
        pats.push(common::Arg::new(ei.clone(), common::unnamed(p)));
        hs.push(common::Arg::new(ei, e.name));
    }
    // `Arg info $ Named (Just $ WithOrigin Inserted $ unranged $ absName b) $
    // absurdP 0`, with `absurdP = VarP (PatternInfo PatOAbsurd []) . DBPatVar
    // absurdPatternName`. The argument name only matters to the printer and
    // is left off.
    let _ = abs_name;
    let absurd_info = tc.st.terms.intern_pattern_info(PatternInfo {
        origin: PatOrigin::PatOAbsurd,
        as_names: Vec::new(),
    });
    let absurd_name = agda_utils::intern("()");
    pats.push(common::Arg::new(
        info.clone(),
        common::unnamed(Pattern::VarP(
            absurd_info,
            DBPatVar {
                name: absurd_name,
                index: 0,
            },
        )),
    ));
    // `Fail [Arg info "()"]`, abstracted: `Fail (hs ++ xs)`.
    hs.push(common::Arg::new(info.clone(), absurd_name));

    let mut ty_info = common::default_arg_info();
    ty_info.modality = modality.clone();
    let clause = Clause {
        lhs_range: agda_syntax::position::Range::None,
        full_range: agda_syntax::position::Range::None,
        tel,
        named_pats: pats.into_boxed_slice(),
        body: None,
        ty: Some(common::Arg::new(ty_info, ret)),
        // "absurd clauses are safe as catch-alls"
        catchall: common::Catchall::YesCatchall(agda_syntax::position::Range::None),
        recursive: ClauseRecursive::NotRecursive,
        // "absurd clauses are unreachable"
        unreachable: Some(true),
        ellipsis: common::ExpandedEllipsis::NoEllipsis,
        where_module: None,
    };
    let cc = tc
        .st
        .add_cc(crate::compiled_clause::CompiledClauses::Fail(hs.into_boxed_slice()));
    // `_funSplitTree = Just $ SplittingDone 0`: nothing in this port reads a
    // split tree back (see `rules::def`'s note on `compile_definition`), so
    // it stays `None` as for every other function. `_funExtLam` is likewise
    // left `None`: its readers here are `isExtendedLambdaName` stand-ins for
    // the error printer and `Cmd_make_case`, neither of which applies.
    let fd = FunctionData {
        clauses: Box::new([clause]),
        compiled: Some(cc),
        split_tree: None,
        treeless: None,
        mutual: Some(Box::new([])),
        terminates: Some(true),
        abstr: crate::monad::state::IsAbstract::ConcreteDef,
        projection: None,
        flags: FunctionFlags(0),
        ext_lam: None,
        with: None,
        is_kan_op: None,
        inv: Default::default(),
        opaque: crate::monad::state::IsOpaque::TransparentDef,
    };
    // `defPolarity = [Nonvariant]`, `defArgOccurrences = [Unused]`, then
    // `abstract tel`: `Invariant`/`Mixed` for every context entry
    // (`Substitute.hs:676-682`).
    let mut pol = vec![Polarity::Invariant; n];
    pol.push(Polarity::Nonvariant);
    let mut occ = vec![Occurrence::Mixed; n];
    occ.push(Occurrence::Unused);
    // `addConstant`'s trailing `currentOrFreshMutualBlock >>= setMutualBlock`,
    // as `rules::data::add_definition` does.
    let mutual = match tc.env.cold.mutual_block {
        Some(m) => m,
        None => tc.st.new_mutual_block(),
    };
    tc.st.add_definition(crate::monad::state::Definition {
        name: aux,
        ty: closed,
        modality,
        polarity: pol.into_boxed_slice(),
        arg_occurrences: occ,
        generalized_params: Box::new([]),
        display: Box::new([]),
        mutual,
        compiled_rep: None,
        instance: None,
        instance_overlap: agda_syntax::common::OverlapMode::DefaultOverlap,
        instance_key: None,
        copy: false,
        matchable: Default::default(),
        no_compilation: false,
        injective: false,
        copattern_lhs: false,
        blocked: crate::syntax_internal::Blocker::never(),
        language: crate::monad::state::Language::WithoutK,
        the_def: Defn::Function(Box::new(fd)),
    });
    Ok(aux)
}

fn hidden_lambda_or_hole(h: &Hiding, e: &a::Expr) -> bool {
    match e {
        a::Expr::AbsurdLam(l) => common::same_hiding(h, &l.hiding),
        a::Expr::Lam(l) => common::same_hiding(h, &l.binding.get_hiding()),
        a::Expr::QuestionMark(_) => true,
        a::Expr::ExtendedLam(_) => true,
        _ => false,
    }
}

fn definitely_introduction(e: &a::Expr) -> bool {
    matches!(
        e,
        a::Expr::Lam(_)
            | a::Expr::AbsurdLam(_)
            | a::Expr::Lit(_)
            | a::Expr::Pi(_)
            | a::Expr::Fun(_)
            | a::Expr::Rec(_)
            | a::Expr::RecUpdate(_)
    )
}

/// The body of `checkExpr'`'s big `case e of`.
/// `catchIlltypedPatternBlockedOnMeta` (`Rules/Term.hs:1011`).
///
/// ```haskell
/// catchIlltypedPatternBlockedOnMeta m handle = do
///   st <- getTC
///   m `catchError` \ err -> do
///     let reraise = throwError err
///     blocker <- maybe reraise return $! case err of
///       TypeError _ s cl -> case clValue cl of
///         SortOfSplitVarError b _                       -> b
///         SplitError (UnificationStuck b c tel us vs _) -> b
///         SplitError (BlockedType b aClosure)           -> Just b
///         CannotEliminateWithPattern b p a              -> b
///         CannotEliminateWithProjection b _ _ _         -> b
///         _                                             -> Nothing
///       _ -> Nothing
///     putTC st
///     handle (err, blocker)
/// ```
///
/// Runs `m` under an undo mark; on a `SplitError.BlockedType` the state is
/// rolled back to the mark (`putTC st`) and the blocker returned.  Every
/// other outcome is passed through, with the state as `m` left it.
///
/// # Deviations
///
/// * `BlockedType`, `UnificationStuck` (`Some` only for the left-hand side's
///   `UnifyBlocked`, `Rules/LHS.hs:1513`) and `SortOfSplitVarError` (`Some`
///   for `checkFibrantSplit`'s blocked sort) carry a blocker in this port.
///   So does `CannotEliminateWithProjection` (`Some` for a projection
///   copattern whose target type is blocked, `notRecord blk`).
///   `CannotEliminateWithPattern` has no blocker field here; it propagates,
///   which rejects or refuses.
/// * "Note that the returned meta might only exists in the state where the
///   error was thrown."  Handled as upstream does (`Rules/Term.hs:1049-1071`,
///   [`blocker_in_reset_state`]): such a meta becomes `neverUnblock`, a
///   meta instantiated by now `alwaysUnblock`, and a blocker that reduces to
///   either re-raises the original error.
pub(crate) fn catch_illtyped_pattern_blocked_on_meta<R>(
    tc: &mut Tc<'_>,
    m: impl FnOnce(&mut Tc<'_>) -> TCM<R>,
) -> TCM<Result<R, crate::syntax_internal::Blocker>> {
    let mark = tc.st.undo_mark();
    match m(tc) {
        Ok(v) => {
            tc.st.commit(mark);
            Ok(Ok(v))
        }
        Err(TCErr::TypeError(d))
            if matches!(
                &d.kind,
                TypeError::SplitError(
                    crate::monad::base::SplitError::BlockedType(..)
                        | crate::monad::base::SplitError::UnificationStuck(Some(_))
                ) | TypeError::SortOfSplitVarError(Some(_))
                    | TypeError::CannotEliminateWithProjection(Some(_), _)
            ) =>
        {
            let b = match &d.kind {
                // `CannotEliminateWithProjection b _ _ _ -> b` (`:1032`).
                TypeError::CannotEliminateWithProjection(Some(b), _) => b.clone(),
                TypeError::SplitError(crate::monad::base::SplitError::BlockedType(b, _))
                | TypeError::SplitError(crate::monad::base::SplitError::UnificationStuck(Some(b)))
                // `SortOfSplitVarError b _ -> b` (`Rules/Term.hs:1028`).
                | TypeError::SortOfSplitVarError(Some(b)) => b.clone(),
                _ => return crate::monad::base::impossible(),
            };
            // `putTC st`.
            tc.st.rollback(mark);
            // `Rules/Term.hs:1049-1071`: re-read the blocker in the reset
            // state.  A meta the reset state does not know is
            // `neverUnblock`, an instantiated one `alwaysUnblock`, an open one
            // stays; and if what is left is either of the two constants the
            // *original error* is re-raised -- never swallowed.
            let b0 = b.clone();
            let b = blocker_in_reset_state(tc, &b);
            if std::env::var_os("RAGDA_META_DEBUG").is_some() {
                eprintln!(
                    "catchIlltypedPatternBlockedOnMeta: {b0:?} -> {b:?} (metas now {})",
                    tc.st.meta_count()
                );
            }
            if b.is_never() || b.is_always() {
                return Err(TCErr::TypeError(d));
            }
            Ok(Err(b))
        }
        Err(e) => {
            tc.st.commit(mark);
            Err(e)
        }
    }
}

/// Does a lambda bind a pattern (`A.Binder (Just p) _`)?
fn lam_has_pattern_binder(b: &a::LamBinding) -> bool {
    match b {
        a::LamBinding::DomainFull(tb) => match &**tb {
            a::TypedBinding::TBind(tb) => tb.names.iter().any(|x| x.thing.thing.pattern.is_some()),
            a::TypedBinding::TLet(_) => false,
        },
        a::LamBinding::DomainFree(b) => b.binder.thing.thing.pattern.is_some(),
    }
}

/// `onBlockingMetasM` over the blocker of a rolled-back attempt
/// (`Rules/Term.hs:1051-1068`):
///
/// ```haskell
/// blocker <- (`onBlockingMetasM` blocker) $ \ x -> lookupMeta x >>= \ case
///   Nothing -> return neverUnblock
///   Just Left{} -> return alwaysUnblock
///   Just (Right m) | InstV{} <- mvInstantiation m -> return alwaysUnblock
///                  | otherwise                    -> return $! unblockOnMeta x
/// ```
///
/// rebuilt through the smart constructors (`Blocker::all` / `Blocker::any`,
/// i.e. `unblockOnAll` / `unblockOnAny`), as `onBlockingMetasM` does.  This
/// port's metas are numbered in creation order and the rollback truncates
/// the store, so "unknown" is an index past its end.  A blocker is a handful
/// of nodes, not user-sized data; the recursion follows `onBlockingMetasM`.
fn blocker_in_reset_state(
    tc: &Tc<'_>,
    b: &crate::syntax_internal::Blocker,
) -> crate::syntax_internal::Blocker {
    use crate::syntax_internal::Blocker as B;
    match b {
        B::UnblockOnAll(s) => B::all(s.iter().map(|b| blocker_in_reset_state(tc, b))),
        B::UnblockOnAny(s) => B::any(s.iter().map(|b| blocker_in_reset_state(tc, b))),
        B::UnblockOnMeta(m) => {
            if m.id >= tc.st.meta_count() as u64 {
                B::never()
            } else if matches!(
                tc.st.meta(*m).instantiation,
                crate::monad::base::MetaInstantiation::InstV(_)
            ) {
                B::always()
            } else {
                B::UnblockOnMeta(*m)
            }
        }
        B::UnblockOnProblem(_) | B::UnblockOnDef(_) => b.clone(),
    }
}

/// The `catchIlltypedPatternBlockedOnMeta` around `checkExpr'`
/// (`Rules/Term.hs:1604`):
///
/// ```haskell
///   `catchIlltypedPatternBlockedOnMeta` \ (err, x) -> do
///     -- We could not check the term because the type of some pattern is blocked.
///     -- It has to be blocked on some meta, so we can postpone,
///     -- being sure it will be retried when a meta is solved
///     -- (which might be the blocking meta in which case we actually make progress).
///     postponeTypeCheckingProblem (CheckExpr cmp e t) x
/// ```
///
/// Upstream wraps *every* `checkExpr'`.  The error it catches can only come
/// from the left-hand-side checker, which an expression reaches through a
/// pattern-matching lambda or a `let` pattern, and the innermost wrapper
/// catches it first; so wrapping exactly those two expression forms is the
/// same, without an undo mark around every expression in the program.
fn postpone_on_blocked_pattern(
    tc: &mut Tc<'_>,
    cmp: Comparison,
    e: &a::Expr,
    t: Type,
    m: impl FnOnce(&mut Tc<'_>) -> TCM<TermId>,
) -> TCM<TermId> {
    match catch_illtyped_pattern_blocked_on_meta(tc, m)? {
        Ok(v) => Ok(v),
        Err(x) => {
            let expr = tc.st.exprs.intern(e);
            let ty = tc.st.terms.promote_ty(t);
            crate::rules::postpone_type_checking_problem(
                tc,
                crate::monad::state::TypeCheckingProblem::CheckExpr { cmp, expr, ty },
                x,
            )
        }
    }
}

fn check_expr_body(
    tc: &mut Tc<'_>,
    cmp: Comparison,
    e: &a::Expr,
    t: Type,
) -> TCM<TermId> {
    match e {
        a::Expr::ScopedExpr(_) | a::Expr::Qualified(_) => crate::monad::base::impossible(),

        a::Expr::QuestionMark(q) => check_question_mark(tc, q, cmp, t),
        a::Expr::Underscore(i) => check_meta(tc, i, cmp, t),

        a::Expr::Lit(l) => check_literal(tc, &l.literal, t),

        a::Expr::Let(l) => {
            let bs: Vec<a::LetBinding> = l.bindings.clone().into_vec();
            // A let *pattern* runs the left-hand-side checker, so this
            // expression can throw a blocked split; see
            // [`postpone_on_blocked_pattern`].
            if bs.iter().any(|b| matches!(b, a::LetBinding::LetPatBind(_))) {
                return postpone_on_blocked_pattern(tc, cmp, e, t, |tc| {
                    check_let_bindings(tc, &bs, |tc| check_expr_cmp(tc, cmp, &l.body, t))
                });
            }
            check_let_bindings(tc, &bs, |tc| check_expr_cmp(tc, cmp, &l.body, t))
        }

        // A binder with a pattern (`λ (v , w) → e`) is `addTypedPatterns`'
        // `let` of it, which runs the left-hand-side checker: the same
        // blocked split the `Let` arm above catches can come out of here,
        // and upstream's `checkExpr'`-wide `catchIlltypedPatternBlockedOnMeta`
        // catches it at *this* expression, in a state where the lambda's
        // domain meta still exists (`Cubical.Functions.Fibration`).
        a::Expr::Lam(l) if lam_has_pattern_binder(&l.binding) => {
            postpone_on_blocked_pattern(tc, cmp, e, t, |tc| match &l.binding {
                a::LamBinding::DomainFull(b) => check_lambda(tc, cmp, b, &l.body, t, e),
                a::LamBinding::DomainFree(b) => {
                    let tb = a::mk_t_bind(
                        agda_syntax::position::HasRange::range(&b.binder),
                        agda_utils::List1::singleton(b.binder.clone()),
                        domain_free_underscore(&b.binder),
                    );
                    // The `checkExpr'` the binder is made `DomainFull` for
                    // is another `CheckExprCall` of the lambda (see below).
                    domain_free_call(tc, b, e, |tc| check_lambda(tc, cmp, &tb, &l.body, t, e))
                }
            })
        }
        a::Expr::Lam(l) => match &l.binding {
            a::LamBinding::DomainFull(b) => check_lambda(tc, cmp, b, &l.body, t, e),
            a::LamBinding::DomainFree(b) => {
                // `domainFree`: a binder with no ascribed type is one with `_`.
                let tb = a::mk_t_bind(
                    agda_syntax::position::HasRange::range(&b.binder),
                    agda_utils::List1::singleton(b.binder.clone()),
                    domain_free_underscore(&b.binder),
                );
                domain_free_call(tc, b, e, |tc| check_lambda(tc, cmp, &tb, &l.body, t, e))
            }
        },

        // A type in term position: check it as a type and coerce `Sort s` into
        // the expected type.
        //
        // `A.Generalized` joins them: upstream's arm is the same three lines
        // after `generalizeType`, and `is_type_` does the `generalizeType`.
        a::Expr::Pi(_) | a::Expr::Fun(_) | a::Expr::Generalized(_) => {
            let t2 = is_type_(tc, e)?;
            let v = tc.st.terms.sort_term(Tier::Scratch, t2.sort);
            let _ = v;
            let ty_of = sort_as_type(tc, t2.sort)?;
            crate::conversion::coerce(tc, cmp, t2.term, ty_of, t)
        }

        a::Expr::DontCare(inner) => {
            if common::is_irrelevant(&tc.env.cold.modality) {
                let v = check_expr_cmp(tc, cmp, inner, t)?;
                Ok(tc.st.terms.dont_care(Tier::Scratch, v))
            } else {
                generic_error(tc, "DontCare may only appear in irrelevant contexts")
            }
        }

        // `Rules/Term.hs:1596`: `A.Dot{} -> typeError InvalidDottedExpression`.
        a::Expr::Dot(_) => type_error(tc, TypeError::InvalidDottedExpression),

        // `A.WithApp _ e es -> typeError $ NotImplemented "type checking of with
        // application"` (`Rules/Term.hs:1528`): upstream's own type error.
        a::Expr::WithApp(_) => {
            type_error(tc, TypeError::NotImplemented("type checking of with application"))
        }

        // `A.Rec _ fs -> checkRecordExpression cmp fs e t ConORec`.
        a::Expr::Rec(r) => crate::rules::record::check_record_expression(
            tc,
            cmp,
            &r.assigns,
            e,
            t,
            common::ConOrigin::ConORec,
        ),
        // `A.RecUpdate kwr ei recexpr fs -> checkRecordUpdate cmp kwr ei recexpr fs e t`.
        a::Expr::RecUpdate(r) => {
            check_record_update(tc, cmp, &r.kw, &r.info, &r.expr, &r.assigns, e, t)
        }
        // `A.RecWhere kwr ei decls fs -> checkRecordWhere cmp kwr ei Nothing decls fs e t`
        // and its `A.RecUpdateWhere` twin (`Rules/Term.hs:1585-1586`).
        a::Expr::RecWhere(r) => {
            check_record_where(tc, cmp, e, &r.kw, &r.info, None, &r.bindings, &r.assigns, t)
        }
        a::Expr::RecUpdateWhere(r) => check_record_where(
            tc,
            cmp,
            e,
            &r.kw,
            &r.info,
            Some(&r.expr),
            &r.bindings,
            &r.assigns,
            t,
        ),
        // `A.AbsurdLam i h -> checkAbsurdLambda cmp i h e t` (`Rules/Term.hs:1550`).
        a::Expr::AbsurdLam(l) => crate::rules::def::set_run_time_mode(tc, |tc| {
            check_absurd_lambda(tc, cmp, &l.info.0, &l.hiding, e, t)
        }),
        // `A.ExtendedLam i di erased qname cs -> checkExtendedLambda cmp i di
        //  erased qname cs e t`.
        //
        // The scope checker has already generated the private definition; all
        // that is left is to check it as one, which is why the body lives in
        // `Rules/Def.hs` rather than here.  See
        // [`crate::rules::def::check_extended_lambda`] for the two obligations
        // — coverage and termination — that a generated definition acquires,
        // and for the shapes that are refused rather than approximated.
        //
        // `cmp` and the whole expression go along for the two postponements:
        // `checkExtendedLambda`'s own `ifBlocked t` and `checkExpr'`'s
        // `catchIlltypedPatternBlockedOnMeta`, both `CheckExpr cmp e t`.
        a::Expr::ExtendedLam(l) => postpone_on_blocked_pattern(tc, cmp, e, t, |tc| {
            crate::rules::def::check_extended_lambda(tc, cmp, e, l, t)
        }),

        // ```haskell
        // e0@(A.App i q (Arg ai e))
        //   | A.Quote _ <- unScope q -> do
        //      if visible ai then do
        //        x  <- quotedName $ namedThing e
        //        ty <- qNameType
        //        coerce cmp (quoteName x) ty t
        //      else typeError $ CannotQuote CannotQuoteHidden
        //   | A.QuoteTerm _ <- unScope q -> ...
        // ```
        //
        // Upstream matches this on the `A.App` node, *before* `appView` ever
        // runs, and so does this arm — it has to, because the head of the
        // application is not a term and `check_application` has nothing to do
        // with it.  See [`check_quote`].
        a::Expr::App(app) if matches!(scoped_expr(&app.fun), a::Expr::Quote(_)) => {
            check_quote(tc, cmp, app, t)
        }
        // `quoteTerm e` is the same shape and a different order of magnitude:
        // it is `doQuoteTerm`, which is `quotingKit` — some forty `getBuiltin`
        // calls (`AGDATERM` and its eleven constructors, `AGDASORT`,
        // `AGDALITERAL`, `ARG`, `ARGINFO`, `ABS`, `HIDING`, `RELEVANCE`,
        // `QUANTITY`, `MODALITY`, `AGDAPATTERN`, `AGDACLAUSE`) none of which
        // `rules::builtin`'s table binds.  Named separately from `quote` so
        // that a census can tell the two apart; they were one message.
        //
        // ```haskell
        //   | A.QuoteTerm _ <- unScope q -> do
        //      if visible ai then do
        //        (et, _) <- inferExpr (namedThing e)
        //        doQuoteTerm cmp et t
        //      else typeError $ CannotQuoteTerm CannotQuoteTermHidden
        // ```
        a::Expr::App(app) if matches!(scoped_expr(&app.fun), a::Expr::QuoteTerm(_)) => {
            if common::not_visible(&app.arg.info.hiding) {
                return crate::rules::type_error(
                    tc,
                    crate::monad::base::TypeError::CannotQuoteTerm(
                        crate::monad::base::CannotQuoteTerm::Hidden,
                    ),
                );
            }
            let (et, _) = infer_expr(tc, &app.arg.thing.thing)?;
            do_quote_term(tc, cmp, et, t)
        }

        // `A.Quote{} -> typeError $ CannotQuote CannotQuoteNothing`: a bare
        // `quote` that is applied to nothing at all.  Reached only when the
        // two arms above did not match, i.e. the `quote` really is naked.
        a::Expr::Quote(_) => crate::rules::type_error(
            tc,
            crate::monad::base::TypeError::CannotQuote(
                agda_syntax::abstract_syntax::CannotQuote::Nothing,
            ),
        ),
        // `A.QuoteTerm{} -> typeError $ CannotQuoteTerm CannotQuoteTermNothing`
        // (`Rules/Term.hs:1545`): reached only when the `A.App` arm above did
        // not match, i.e. the `quoteTerm` is applied to nothing.
        a::Expr::QuoteTerm(_) => crate::rules::type_error(
            tc,
            crate::monad::base::TypeError::CannotQuoteTerm(
                crate::monad::base::CannotQuoteTerm::Nothing,
            ),
        ),
        // `A.Unquote{} -> unquoteError NakedUnquote` (`Rules/Term.hs:1546`).
        a::Expr::Unquote(_) => crate::rules::type_error(
            tc,
            crate::monad::base::TypeError::UnquoteFailed(
                crate::monad::base::UnquoteError::NakedUnquote,
            ),
        ),
        // A macro applied to nothing: upstream reaches `checkApplication`
        // through `appView`, with no arguments.
        a::Expr::Macro(_) => crate::rules::application::check_application(tc, cmp, e, &[], t),
        a::Expr::Highlighted(h) => check_expr_cmp(tc, cmp, &h.expr, t),

        // Application, and everything that is an application of zero arguments.
        _ => {
            let (hd, args) = app_view_m(tc, e)?;
            let args: Vec<&NamedArg<a::Expr>> = args.iter().map(AsRef::as_ref).collect();
            crate::rules::application::check_application(tc, cmp, &hd, &args, t)
        }
    }
}

/* -------------------------------------------------------------------------- */
/* Inference                                                                  */
/* -------------------------------------------------------------------------- */

/// `inferExpr`: check against a fresh meta, except for applications, where the
/// head's type is genuinely inferred.
pub fn infer_expr(tc: &mut Tc<'_>, e0: &a::Expr) -> TCM<(TermId, Type)> {
    infer_expr_exh(tc, crate::rules::ExpandHidden::DontExpandLast, e0)
}

/// `inferExpr' exh` (`Rules/Term.hs:1902`); [`infer_expr`] is
/// `inferExpr' DontExpandLast`.
pub fn infer_expr_exh(
    tc: &mut Tc<'_>,
    exh: crate::rules::ExpandHidden,
    e0: &a::Expr,
) -> TCM<(TermId, Type)> {
    // `traceCall (InferExpr e)`: the expression's range.
    let r = agda_syntax::position::HasRange::range(e0);
    hl_call(tc, e0, |tc| {
        tc.with_display_range(&r, |tc| {
            crate::error_pretty::trace_infer_expr(tc, e0, |tc| infer_expr_exh_(tc, exh, e0))
        })
    })
}

fn infer_expr_exh_(
    tc: &mut Tc<'_>,
    exh: crate::rules::ExpandHidden,
    e0: &a::Expr,
) -> TCM<(TermId, Type)> {
    let e = scoped_expr(e0);
    let (hd, args) = app_view_m(tc, e)?;
    if is_def_or_var(&hd) {
        let args: Vec<&NamedArg<a::Expr>> = args.iter().map(AsRef::as_ref).collect();
        return crate::rules::application::infer_application_exh(tc, exh, &hd, &args);
    }
    drop(args);
    let t = new_type_meta(tc)?;
    let v = check_expr_cmp(tc, Comparison::CmpEq, e, t)?;
    Ok((v, t))
}

/// `defOrVar` (`Rules/Term.hs:1915`), widened to constructor heads.
///
/// Upstream's is `Var`/`Def'`/`Proj` only; every other head is inferred by
/// `checkExpr'` against a fresh type meta.  A **meta** head (`_`/`?`) must
/// take that route: it reaches `checkApplication`, whose
/// `turnOffExpandLastIfExistingMeta` (`Rules/Application.hs:490`, issues
/// #3019/#4170) keeps hidden lambdas out of the arguments of an existing meta.
/// Inferring it here instead inserted them, so `tcUnify`'s `inferExpr` of a
/// quoted macro hole `_X y` with `y : {n : Nat} → Set` built `_X (λ {n} → y
/// {_n})`, outside the pattern fragment, and the hole was never solved
/// (`Succeed/Issue3019`).
///
/// A **constructor** head takes it too, as upstream.  It used to be inferred
/// here, under `inferExpr`'s `DontExpandLast`, so a bare `con c []` from
/// `tcUnify` kept its whole hidden telescope un-instantiated: unifying
/// `quote UARelReindex.id` against a hole compared the hole's level `1` with
/// the constructor's own bound `ℓA` (`@3`) and failed `[UnequalTerms]`
/// (cubical `Cubical.Displayed.Auto`'s `tryId`).  `checkExpr'` against a
/// fresh type meta inserts the hidden arguments.
fn is_def_or_var(e: &a::Expr) -> bool {
    matches!(
        scoped_expr(e),
        a::Expr::Var(_) | a::Expr::Def_(_) | a::Expr::Proj(_)
    )
}

/* -------------------------------------------------------------------------- */
/* The application view                                                       */
/* -------------------------------------------------------------------------- */

/// `appView`: peel `App` nodes off, outermost-last.
///
/// This is `Syntax/Abstract/Views.hs`'s pure `appView`, which does *not* turn a
/// postfix projection into a prefix application.  Every elaboration path goes
/// through [`app_view_m`] instead; this one is kept for the callers that only
/// want the shape.
///
/// The loop is explicit rather than recursive: the spine of `f a b c … z` is as
/// long as the source line, not bounded by anything, and the port forbids
/// unbounded recursion on user-controlled depth.
#[must_use]
pub fn app_view(e: &a::Expr) -> (&a::Expr, Vec<&NamedArg<a::Expr>>) {
    let mut args: Vec<&NamedArg<a::Expr>> = Vec::new();
    let mut cur = scoped_expr(e);
    while let a::Expr::App(app) = cur {
        args.push(&app.arg);
        cur = scoped_expr(&app.fun);
    }
    args.reverse();
    (cur, args)
}

/// `appViewM` (`Rules/Term.hs:1454`): [`app_view`], but a postfix projection
/// `e .f` becomes the prefix application `f e` with the `ArgInfo` the
/// projection's *principal argument* has.
///
/// ```haskell
/// go = \case
///   A.ScopedExpr _ e -> go e
///   A.App _ e1 e2
///     | A.Dot _ e2' <- unScope $ namedArg e2
///     , Just (f0, hd) <- maybeProjTurnPostfix e2'
///     -> do ai <- case getUnambiguous f0 of
///             Just f -> isProjection f >>= \case
///               Just p | isProperProjection_ p -> pure $ projArgInfo p
///               _ -> pure defaultArgInfo
///             Nothing -> pure defaultArgInfo
///           return (Application hd, singleton (unnamedArg ai e1))
///   A.App _ e1 arg -> second (`DL.snoc` arg) <$> go e1
///   e -> return (Application e, mempty)
/// ```
///
/// Issue #8300: `x .f` is postfix syntax for `f {{x}}` when `f`'s principal
/// argument is an instance argument, and the pure `appView` gets that wrong.
/// Note the guard is `isProperProjection_`, i.e. `projProper` is `Just`: a
/// projection-*like* function keeps `defaultArgInfo`.
///
/// # Deviation from the Haskell original
///
/// Upstream rebuilds the whole spine as owned `NamedArg`s.  Here exactly one
/// argument — the record value that used to be the function — is new, so the
/// result is a `Cow` spine: the common case still borrows every argument out of
/// the abstract syntax and copies nothing.
pub fn app_view_m<'e>(
    tc: &mut Tc<'_>,
    e: &'e a::Expr,
) -> TCM<(
    std::borrow::Cow<'e, a::Expr>,
    Vec<std::borrow::Cow<'e, NamedArg<a::Expr>>>,
)> {
    use std::borrow::Cow;
    let mut args: Vec<Cow<'e, NamedArg<a::Expr>>> = Vec::new();
    let mut cur = scoped_expr(e);
    let mut head: Option<a::Expr> = None;
    while let a::Expr::App(app) = cur {
        // `A.Dot _ e2' <- unScope $ namedArg e2, Just (f0, hd) <-
        // maybeProjTurnPostfix e2'`.  Upstream has no `getHiding` guard here
        // (the *pure* `appView'` does); the scope checker has already rejected
        // a hidden dotted argument with `IllegalHidingInPostfixProjection`.
        let dotted = match scoped_expr(&app.arg.thing.thing) {
            a::Expr::Dot(d) => {
                agda_syntax::abstract_syntax::views::maybe_proj_turn_postfix(&d.expr)
            }
            _ => None,
        };
        if let Some((f0, hd)) = dotted {
            let ai = match f0.get_unambiguous() {
                Some(f) => crate::rules::application::proj_arg_info_proper(tc, f)
                    .unwrap_or_else(common::default_arg_info),
                None => common::default_arg_info(),
            };
            // `singleton (unnamedArg ai e1)`, then the outer arguments.
            args.push(Cow::Owned(common::Arg::new(
                ai,
                agda_syntax::common::Named::new(None, app.fun.clone()),
            )));
            head = Some(hd);
            break;
        }
        args.push(Cow::Borrowed(&app.arg));
        cur = scoped_expr(&app.fun);
    }
    args.reverse();
    // The rewritten head (`Proj ProjPostfix x`) is freshly built and cannot be
    // borrowed out of `e`; every other head is.
    Ok(match head {
        Some(h) => (std::borrow::Cow::Owned(h), args),
        None => (std::borrow::Cow::Borrowed(cur), args),
    })
}

/* -------------------------------------------------------------------------- */
/* Definitions                                                                */
/* -------------------------------------------------------------------------- */

/// `instantiateDef =<< getConstInfo`, as far as the elaborator needs it: the
/// type and the `Defn`, **relativised to the current context**.
///
/// # The module parameters are applied here, and only here
///
/// The signature stores closed definitions
/// ([`decl::add_constant`](crate::rules::decl::add_constant)'s `abstract
/// tel`), so `f` declared inside `module M (A : Set)` has the recorded type
/// `(A : Set) → …`.  Every one of upstream's `getConstInfo` calls in
/// `Rules/Application.hs` is immediately followed by `instantiateDef`, which
/// applies the module parameters that are in scope *here*, and the returned
/// elims are the ones the head has to carry.  Returning the raw signature type
/// instead is the wrong-accept the old
/// [`check_section`](crate::rules::decl::check_section) refused to risk.
///
/// The third component is that elim list, so that the caller can build the
/// head; it is empty for every name outside a parameterised module, which is
/// every name until a section is entered.
pub fn const_info(
    tc: &mut Tc<'_>,
    q: &a::name::QName,
) -> TCM<Option<(crate::syntax_internal::QNameId, Type, Defn, Vec<crate::syntax_internal::Elim>)>> {
    let qid = tc.st.terms.intern_qname(q.clone());
    let Some((ty, defn)) = tc
        .st
        .def_id(qid)
        .and_then(|d| crate::opacity::visible_def(tc.st, &tc.env, d))
        .map(|d| (d.ty.get(), d.the_def.clone()))
    else {
        return Ok(None);
    };
    let vs = crate::rules::decl::free_vars_to_apply(tc, q)?;
    let (ty, defn) = crate::rules::decl::instantiate_def(tc, ty, defn, &vs)?;
    Ok(Some((qid, ty, defn, vs)))
}

/// Report a name that the scope checker resolved but the signature does not
/// have — i.e. a declaration this wave cannot check.
pub fn no_such_def<T>(tc: &mut Tc<'_>, q: &a::name::QName) -> TCM<T> {
    let qid = tc.st.terms.intern_qname(q.clone());
    // [`const_info`] also answers `None` for `getConstInfo'`'s `Left
    // SigAbstract`: the name *is* defined, as a constructor of an `abstract`
    // data type that is not accessible here.  Upstream's `getOrigConHead`
    // reports that as `AbstractConstructorNotInScope` (`Datatypes.hs:56`).
    if let Some(Err(crate::opacity::SigAbstract)) = tc
        .st
        .def_id(qid)
        .and_then(|d| crate::opacity::get_const_info(tc.st, &tc.env, d))
    {
        return type_error(tc, TypeError::AbstractConstructorNotInScope(qid));
    }
    type_error(tc, TypeError::NoSuchName(qid))
}


/* -------------------------------------------------------------------------- */
/* unfoldInlined                                                              */
/* -------------------------------------------------------------------------- */

/// The `m < n` arm of `match'` at a `Done xs t` for [`unfold_inlined`]:
/// `Some(λ xs_{m..} → t[es])` when `v = f es` has every elimination an
/// application and fewer of them than `f`'s `Done` binds; `None` otherwise
/// (including when `may_unfold` declines `f`, as `unfoldDefinitionStep`
/// would).
fn unfold_underapplied_done(
    tc: &mut Tc<'_>,
    f: crate::syntax_internal::QNameId,
    v: TermId,
) -> TCM<Option<TermId>> {
    use crate::compiled_clause::CompiledClauses;
    let Some(did) = tc.st.def_id(f) else {
        return Ok(None);
    };
    let Some(def) = tc.st.definition(did) else {
        return Ok(None);
    };
    if !crate::reduce::may_unfold(tc, f, def) {
        return Ok(None);
    }
    let Defn::Function(fd) = &def.the_def else {
        return Ok(None);
    };
    let Some(tree) = fd.compiled.and_then(|cc| tc.st.cc_tree(cc)) else {
        return Ok(None);
    };
    let CompiledClauses::Done(d) = &*tree else {
        return Ok(None);
    };
    let es: Vec<crate::syntax_internal::Elim> = tc.st.terms.spine(v).to_vec();
    if es.len() >= d.bound_vars.len() {
        return Ok(None);
    }
    let Some(args) = crate::conversion::all_apply_elims(&es) else {
        return Ok(None);
    };
    let mut t = d.body;
    for x in d.bound_vars[args.len()..].iter().rev() {
        let info = tc.st.terms.intern_arg_info(x.info.clone());
        t = tc.st.terms.lam(
            Tier::Scratch,
            info,
            crate::syntax_internal::Abs {
                kind: crate::syntax_internal::AbsKind::Abs,
                name: *x.un_arg(),
                body: t,
            },
        );
    }
    // `toSubst = parallelS . reverse . map unArg`: the last argument is
    // de Bruijn 0.
    let us: Vec<TermId> = args.iter().rev().map(|(_, u)| *u).collect();
    let rho = crate::substitute::parallel_s(&mut tc.st.terms, &us);
    Ok(Some(crate::substitute::apply_subst_term(&mut tc.st.terms, Tier::Scratch, rho, t)))
}

/// `unfoldInlined` (`Reduce.hs:926`).
///
/// ```haskell
/// unfoldInlined v = do
///   inTypes <- viewTC eWorkingOnTypes
///   case v of
///     _ | inTypes -> return v -- Don't inline in types (to avoid unfolding of goals)
///     Def f es -> do
///       ...
///       case def of -- Only for simple definitions with no pattern matching
///         Function{ funCompiled = Just Done{} }
///           | (defCopy info || def ^. funInline), not irr ->
///             liftReduce $ ignoreBlocking <$> unfoldDefinitionE continue (Def f []) f es
///         _ -> return v
///     _ -> return v
/// ```
///
/// Upstream runs it on the result of every `checkExpr'` (`Rules/Term.hs:1500`),
/// which is where [`check_expr_cmp`] calls it. That placement, not
/// `instantiateFull`, is why `{-# INLINE f #-}` only affects uses checked
/// *after* the pragma — the reason `test/Succeed/Issue6660-greet.agda` puts its
/// pragmas where it does.
///
/// # One step, and only of `f`
///
/// `unfoldDefinitionE continue` with `continue = return . notBlocked` unfolds
/// `f` once and does not reduce the result further (copies aside). Here that
/// is `whnf` scoped to `ReduceDefs::OnlyReduceDefs({f})`: the machine may
/// unfold `f` and nothing else, so a result headed by another definition, a
/// constructor, or a primitive stops exactly where upstream's does. It also
/// inherits `may_unfold`'s checks — an `INLINE` function whose termination is
/// not yet confirmed is left alone, which is fewer inlinings, never a wrong
/// one.
///
/// Unfolding is a definitional step, so this cannot change what is accepted
/// except through the *shape* later passes see — the termination checker in
/// particular, which is the point: `test/Succeed/Issue4702.agda` terminates
/// only once `case_of_` is inlined into `plus`.
pub(crate) fn unfold_inlined(tc: &mut Tc<'_>, v: TermId) -> TCM<TermId> {
    use crate::compiled_clause::CompiledClauses;
    use crate::monad::state::FunctionFlags;

    if tc.env.cold.working_on_types {
        return Ok(v);
    }
    let mut v = v;
    // Copies are unfolded repeatedly (`continue = unfoldInlined` for them);
    // the loop is bounded by the copy chain, and the bound below makes that
    // explicit rather than trusting it.
    for _ in 0..64 {
        let Term::Def(f, _) = tc.st.terms.view(v) else {
            return Ok(v);
        };
        let Some(did) = tc.st.def_id(f) else {
            return Ok(v);
        };
        let (eligible, is_copy) = match tc.st.definition(did) {
            Some(def) => match &def.the_def {
                Defn::Function(fd) => {
                    let done = fd.compiled.and_then(|cc| tc.st.cc_tree(cc)).is_some_and(|t| {
                        matches!(&*t, CompiledClauses::Done(_))
                    });
                    let irr = matches!(
                        def.modality.relevance,
                        agda_syntax::common::Relevance::Irrelevant(..)
                    );
                    let inline = fd.flags.has(FunctionFlags::INLINE);
                    (done && !irr && (def.copy || inline), def.copy)
                }
                _ => (false, false),
            },
            None => (false, false),
        };
        if !eligible {
            return Ok(v);
        }
        // `Done xs t` with fewer eliminations than `xs`:
        // `| m < n -> yes $ applySubst (toSubst es) $ foldr lam t (drop m xs)`
        // (`CompiledClause/Match.hs:87`) — an under-applied inline function
        // unfolds to a lambda.  This port's batch `whnf` goes stuck there (a
        // documented deviation of `reduce::finish_done`), so it is done here
        // directly; e.g. `cong fun p` is `λ i → fun (p i)`, which is what lets
        // the termination checker see `fun`'s argument `p i` (ccl
        // `Cubical.HITs.SetTruncation.Properties`, `rec→Gpd.Helim.fun`).
        if let Some(u) = unfold_underapplied_done(tc, f, v)? {
            v = u;
            if !is_copy {
                return Ok(v);
            }
            continue;
        }
        let only: rustc_hash::FxHashSet<crate::syntax_internal::QNameId> = std::iter::once(f).collect();
        let r = tc.scoped(
            |e| {
                std::rc::Rc::make_mut(&mut e.cold).reduce_defs =
                    crate::monad::base::ReduceDefs::OnlyReduceDefs(std::rc::Rc::new(only))
            },
            |tc| crate::reduce::whnf(tc, v),
        )?;
        let r = r.ignore();
        if r == v {
            // Under-applied, or `may_unfold` declined: upstream's
            // `NoReduction` — return `v` unchanged.
            return Ok(v);
        }
        v = r;
        if !is_copy {
            return Ok(v);
        }
    }
    Ok(v)
}
