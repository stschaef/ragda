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
//! * `localScope` / `setScope` do nothing: the scope is not in `TCState` here,
//!   because `ConcreteToAbstract` runs to completion before the type checker
//!   starts.  `A.ScopedExpr` and `A.Qualified` are therefore just stripped
//!   ([`scoped_expr`]) instead of being interpreted.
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

/// `scopedExpr`: strip the scope annotations the scope checker left.
///
/// Upstream this also *installs* the scope in `TCState`, because interaction
/// points need it.  Here the scope is not in `TCState`; see the module note.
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
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum UnivSize {
    USmall,
    ULarge,
}

/// `isNameOfUniv`: is this the name of `Prop`, `Set` or `SSet` (or their `ω`
/// forms)?
///
/// # Deviation from the Haskell original
///
/// Upstream asks the `BUILTIN` table, via `sortKit`.  `Monad/Builtin.hs` is
/// unported (the `TCState` note on `set_nat_constructors` says so), so this
/// matches on the name instead: the base name is `Set`/`Prop`/`SSet`/`Setω`/…
/// and the innermost module component is `Primitive`.  Both of the ways a
/// universe name can come into existence produce that shape — either
/// `Agda.Primitive` was really imported, or `importPrimitives` synthesised
/// `<root>.Primitive` — so the test is exact for well-scoped input.  It would
/// misfire on a user module called `Primitive` that exports a definition called
/// `Set`; the `BUILTIN` table will fix that when it lands.
#[must_use]
pub fn is_name_of_univ(q: &a::name::QName) -> Option<(UnivSize, Univ)> {
    let m = q.module_name.to_list();
    let last = m.last()?;
    if last.canonical.to_raw_name() != "Primitive" {
        return None;
    }
    let base = q.name.canonical.to_raw_name();
    let (size, rest) = match base.strip_suffix('\u{3c9}') {
        Some(r) => (UnivSize::ULarge, r.to_string()),
        None => (UnivSize::USmall, base),
    };
    let u = match rest.as_str() {
        "Set" => Univ::UType,
        "Prop" => Univ::UProp,
        "SSet" => Univ::USSet,
        _ => return None,
    };
    Some((size, u))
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
/// bound name.  Here `name` is left [`NamedNameId::NONE`] when no name was
/// written, and the readers ([`crate::rules::application::dom_label`]) fall
/// back to the binder name, which is the same string.  That keeps the nine
/// other `Dom` construction sites — none of which has a `NamedArg` to take a
/// label from — behaving exactly as they did.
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
/// panic (PORTING.md's rule against panicking on user-reachable paths).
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
    let term = tc
        .st
        .terms
        .pi(Tier::Scratch, d, Abs::abs(name, cod));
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
    tc.trace_call(Call::IsTypeCall, |tc| {
        let ty = sort_as_type(tc, s)?;
        let v = check_expr_cmp(tc, cmp, e, ty)?;
        Ok(Type { sort: s, term: v })
    })
}

/// `isType_`: check that `e` is a type and infer its minimal sort.
pub fn is_type_(tc: &mut Tc<'_>, e: &a::Expr) -> TCM<Type> {
    tc.trace_call(Call::IsTypeCall, |tc| is_type_go(tc, e))
}

fn is_type_fallback(tc: &mut Tc<'_>, e: &a::Expr) -> TCM<Type> {
    let s = crate::meta_vars::new_sort_meta(tc)?;
    is_type_cmp(tc, Comparison::CmpEq, e, s)
}

fn is_type_go(tc: &mut Tc<'_>, e0: &a::Expr) -> TCM<Type> {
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
            check_pi_telescope(tc, &tel, &p.body)
        }

        // `Prop`/`Set`/`SSet` and their ω forms, applied to nothing.
        a::Expr::Def_(d) => {
            if let Some((size, u)) = is_name_of_univ(&d.name) {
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
            is_type_fallback(tc, e)
        }

        // `Set ℓ`.
        a::Expr::App(app) => {
            let f = scoped_expr(&app.fun);
            if common::visible(&app.arg) {
                if let a::Expr::Def_(d) = f {
                    if d.suffix == a::name::Suffix::NoSuffix {
                        if let Some((UnivSize::USmall, u)) = is_name_of_univ(&d.name) {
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
            is_type_fallback(tc, e)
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

        _ => is_type_fallback(tc, e),
    }
}

/// `return . sort`: the `Type` whose term is the sort `s`.
fn sort_of(tc: &mut Tc<'_>, s: SortId) -> TCM<Type> {
    sort_as_type(tc, s)
}

/// `checkLevel`.
fn check_level(tc: &mut Tc<'_>, arg: &NamedArg<a::Expr>) -> TCM<LevelId> {
    let lvl = crate::conversion::levels::level_type_pub(tc);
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
    match scoped_expr(e0) {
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
    let Some((b, rest)) = tel.split_first() else {
        return is_type_(tc, body);
    };
    match b {
        a::TypedBinding::TLet(l) => {
            let bs: Vec<a::LetBinding> = l.bindings.clone().into_vec();
            check_let_bindings(tc, &bs, |tc| check_pi_telescope(tc, rest, body))
        }
        a::TypedBinding::TBind(tb) => {
            if !tb.info.tactic.is_empty() {
                return Err(TCErr::NotImplemented("@tactic attribute on a binder"));
            }
            let names: Vec<NamedArg<a::Binder>> = tb.names.clone().into_vec();
            check_pi_binders(tc, &names, &tb.ty, rest, body)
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
    // `checkAllIrrelevanceAllowed xs` (`Rules/Term.hs:328`), which sits inside
    // `checkDomain` upstream too.  A no-op unless `--no-irrelevance`.
    crate::rules::modality::check_arg_irrelevance_allowed(tc, info)?;
    let q = info.modality.quantity.clone();
    let c = info.modality.cohesion;
    crate::rules::modality::apply_quantity_to_judgement(tc, &q, |tc| {
        crate::rules::modality::apply_cohesion_to_context(tc, c, |tc| is_type_(tc, e))
    })
}

fn check_pi_binders(
    tc: &mut Tc<'_>,
    names: &[NamedArg<a::Binder>],
    ty: &a::Expr,
    rest: &[a::TypedBinding],
    body: &a::Expr,
) -> TCM<Type> {
    let Some((x, more)) = names.split_first() else {
        return check_pi_telescope(tc, rest, body);
    };
    if x.thing.thing.pattern.is_some() {
        return Err(TCErr::NotImplemented("pattern binder in a Pi telescope"));
    }
    // The domain is re-checked in the current context for every name, which is
    // exactly the raising `namedBindsToTel1` performs.
    let a = check_domain(tc, &x.info, ty)?;
    // `namedBindsToTel1 xs t` builds each entry with `domFromNamedArgName`, so
    // the label the user wrote in `{lbl = x : A}` reaches the `Dom`.
    let d = mk_dom_named(tc, &x.info, x.thing.name.as_ref(), a);
    let n = x.thing.thing.name.un_bind();
    let s = sym(&n.to_arg_name());
    let cod = add_context_var(
        tc,
        Some(n.id),
        CxEntry { name: s, dom: d },
        |tc| check_pi_binders(tc, more, ty, rest, body),
    )?;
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
    match b {
        a::LetBinding::LetBind(lb) => {
            // `checkIrrelevanceAllowed info` (`Rules/Term.hs:1996`).
            crate::rules::modality::check_arg_irrelevance_allowed(tc, &lb.arg_info)?;
            // `checkLetBinding'`: the type is a type (`workOnTypes`), and the
            // body is checked in the binding's own modal position
            // (`applyModalityToContext info`).
            let t = crate::rules::modality::work_on_types(tc, |tc| is_type_(tc, &lb.ty))?;
            let m = lb.arg_info.modality.clone();
            let v = crate::rules::modality::apply_modality_to_context(tc, &m, |tc| {
                check_expr(tc, &lb.body, t)
            })?;
            add_let_binding(tc, lb.name.un_bind().id, v, t, m, k)
        }
        // `let f : A` with no body: upstream binds it as an axiom in the
        // signature.  There is no signature entry to make here without
        // `Rules/Decl.hs`, so it is bound to a fresh meta of that type, which
        // is sound (it is an opaque inhabitant) but loses the name.
        a::LetBinding::LetAxiom(lb) => {
            // `checkIrrelevanceAllowed info` (`Rules/Term.hs:2007`).
            crate::rules::modality::check_arg_irrelevance_allowed(tc, &lb.arg_info)?;
            let t = crate::rules::modality::work_on_types(tc, |tc| is_type_(tc, &lb.ty))?;
            let (_, v) = crate::meta_vars::new_value_meta(tc, t)?;
            add_let_binding(tc, lb.name.un_bind().id, v, t, lb.arg_info.modality.clone(), k)
        }
        // Only for highlighting; upstream's `checkLetBinding' A.LetOpen{} ret = ret`.
        a::LetBinding::LetOpen(_) => k(tc),
        a::LetBinding::LetPatBind(_) => Err(TCErr::NotImplemented(
            "let pattern binding (needs Rules/LHS.hs)",
        )),
        a::LetBinding::LetApply(_) => Err(TCErr::NotImplemented(
            "let module application (needs Rules/Decl.hs)",
        )),
    }
}

/* -------------------------------------------------------------------------- */
/* Lambdas                                                                    */
/* -------------------------------------------------------------------------- */

/// `checkLambda`.
pub fn check_lambda(
    tc: &mut Tc<'_>,
    cmp: Comparison,
    b: &a::TypedBinding,
    body: &a::Expr,
    target: Type,
) -> TCM<TermId> {
    match b {
        a::TypedBinding::TLet(l) => {
            let bs: Vec<a::LetBinding> = l.bindings.clone().into_vec();
            check_let_bindings(tc, &bs, |tc| check_expr_cmp(tc, cmp, body, target))
        }
        a::TypedBinding::TBind(tb) => {
            if !tb.info.tactic.is_empty() {
                // Upstream: `typeError TacticAttributeNotAllowed`.
                return generic_error(tc, "@tactic attribute is not allowed here");
            }
            let names: Vec<NamedArg<a::Binder>> = tb.names.clone().into_vec();
            // `checkAllIrrelevanceAllowed xs` (`Rules/Term.hs:545`).  A no-op
            // unless `--no-irrelevance`; `λ .x → e` is the shape it catches.
            for x in &names {
                crate::rules::modality::check_arg_irrelevance_allowed(tc, &x.info)?;
            }
            // `possiblePath = numbinds == 1 && isUnderscore (unScope typ) &&
            // isRelevant info && visible info`.
            let possible_path = names.len() == 1
                && scoped_expr(&tb.ty).is_underscore()
                && common::is_relevant(&names[0].info)
                && common::visible(&names[0].info);
            if possible_path {
                if let Some(v) = try_seeing_if_path(tc, cmp, b, &names[0], body, target)? {
                    return Ok(v);
                }
            }
            check_lambda_binders(tc, cmp, &names, &tb.ty, body, target)
        }
    }
}

/// `checkLambda'`'s `trySeeingIfPath` arm, plus the `useTargetType` test that
/// precedes it (`numbinds == 1 && not (null tel)`).
///
/// ```haskell
/// trySeeingIfPath = do
///   let postpone' blocker tgt =
///         ifM (isNothing <$> cubicalOption) {-then-} (dontUseTargetType True)
///                                           {-else-} $ postpone blocker tgt
///   ifBlocked target postpone' $ \ _ t -> do
///     ifNotM (isPathType <$> pathView t) (dontUseTargetType False) {-else-} do
///       checkPath (List1.head xps) typ body t
/// ```
///
/// `None` means "fall through to [`check_lambda_binders`]", which is this
/// port's merged `useTargetType`/`dontUseTargetType`: the target is a `Pi`,
/// or it is blocked without `--cubical`, or it is not a path type.
fn try_seeing_if_path(
    tc: &mut Tc<'_>,
    cmp: Comparison,
    b: &a::TypedBinding,
    x: &NamedArg<a::Binder>,
    body: &a::Expr,
    target: Type,
) -> TCM<Option<TermId>> {
    let tgt = crate::reduce::whnf(tc, target.term)?;
    if let Term::Pi(..) = tc.st.terms.term(*tgt.value()) {
        return Ok(None);
    }
    if let crate::syntax_internal::Blocked::Blocked(blocker, _) = &tgt {
        if tc.st.pragma_options().cubical.is_none() {
            return Ok(None);
        }
        // `postpone blocker tgt = postponeTypeCheckingProblem (CheckExpr cmp
        // (A.Lam A.exprNoRange (A.DomainFull b) body) tgt) blocker`.
        let lam = a::Expr::Lam(Box::new(a::expr::Lam {
            info: agda_syntax::info::expr_no_range(),
            binding: a::LamBinding::DomainFull(Box::new(b.clone())),
            body: body.clone(),
        }));
        let expr = tc.st.exprs.intern_owned(lam);
        let ty = tc.st.terms.promote_ty(target);
        let blocker = blocker.clone();
        return crate::rules::postpone_type_checking_problem(
            tc,
            crate::monad::state::TypeCheckingProblem::CheckExpr { cmp, expr, ty },
            blocker,
        )
        .map(Some);
    }
    let t = Type {
        sort: target.sort,
        term: tgt.ignore(),
    };
    if !crate::monad::builtin::path_view(tc, t).is_path_type() {
        return Ok(None);
    }
    check_path(tc, x, body, t).map(Some)
}

/// `f `apply` [argN u]`.
fn apply_arg_n(tc: &mut Tc<'_>, f: TermId, u: TermId) -> TermId {
    let info = tc.st.terms.intern_arg_info(common::default_arg_info());
    crate::substitute::apply_elims(
        &mut tc.st.terms,
        Tier::Scratch,
        f,
        &[crate::syntax_internal::Elim::Apply(info, u)],
    )
}

/// `checkPath` (`Rules/Term.hs:466`): a lambda checked against a path type.
///
/// ```haskell
/// checkPath xp typ body ty = do
///   case (A.extractPattern $ namedArg xp) of
///    Just{}  -> setCurrentRange xp $ typeError PatternInPathLambda
///    Nothing -> do
///     let x    = updateNamedArg (A.unBind . A.binderName) xp
///         info = getArgInfo x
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
///
/// The two `equalTerm`s are the whole content of a path: without them `λ i
/// → e` would inhabit `PathP A a b` for *any* endpoints.
///
/// # Deviation from the Haskell original
///
/// `blockTerm ty` is not reproduced: this port runs the two endpoint
/// comparisons directly, so a comparison that cannot be decided yet is left as
/// a constraint on the enclosing problem rather than turned into a blocked
/// term.  Both reject exactly the same programs -- an unsolvable endpoint
/// constraint is an error either way -- and the one observable difference is
/// *when* a postponed endpoint mismatch is reported, not whether.
fn check_path(
    tc: &mut Tc<'_>,
    xp: &NamedArg<a::Binder>,
    body: &a::Expr,
    ty: Type,
) -> TCM<TermId> {
    if xp.thing.thing.pattern.is_some() {
        return type_error(tc, TypeError::PatternInPathLambda);
    }
    let n = xp.thing.thing.name.un_bind().clone();
    let xs = sym(&n.to_arg_name());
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
    let interval = crate::primitive::cubical::base::prim_interval_type(tc)?;
    let info_id = tc.st.terms.intern_arg_info(xp.info.clone());
    let dom = tc.st.terms.alloc_dom(
        Tier::Scratch,
        Dom {
            info: info_id,
            name: crate::syntax_internal::NamedNameId::NONE,
            is_finite: false,
            tactic: None,
            sort: Some(interval.sort),
            value: interval.term,
        },
    );
    // `El (raise 1 s) (raise 1 (unArg typ) `apply` [argN $ var 0])`.
    let body_ty = {
        let rho = crate::substitute::raise_s(&mut tc.st.terms, 1);
        let s1 = crate::substitute::apply_subst_sort(&mut tc.st.terms, Tier::Scratch, rho, s);
        let typ1 = crate::substitute::apply_subst_term(&mut tc.st.terms, Tier::Scratch, rho, typ);
        let v0 = tc.st.terms.var(Tier::Scratch, 0, &[]);
        let term = apply_arg_n(tc, typ1, v0);
        Type { sort: s1, term }
    };
    let v = add_context_var(tc, Some(n.id), CxEntry { name: xs, dom }, |tc| {
        check_expr(tc, body, body_ty)
    })?;
    let i0 = crate::primitive::cubical::base::prim_izero(tc)?;
    let i1 = crate::primitive::cubical::base::prim_ione(tc)?;
    let lhs2 = {
        let rho = crate::substitute::singleton_s(&mut tc.st.terms, i0);
        crate::substitute::apply_subst_term(&mut tc.st.terms, Tier::Scratch, rho, v)
    };
    let rhs2 = {
        let rho = crate::substitute::singleton_s(&mut tc.st.terms, i1);
        crate::substitute::apply_subst_term(&mut tc.st.terms, Tier::Scratch, rho, v)
    };
    let t = tc.st.terms.lam(Tier::Scratch, info_id, Abs::abs(xs, v));
    let btyp0 = {
        let term = apply_arg_n(tc, typ, i0);
        Type { sort: s, term }
    };
    let btyp1 = {
        let term = apply_arg_n(tc, typ, i1);
        Type { sort: s, term }
    };
    crate::conversion::equal_term(tc, btyp0, lhs2, lhs)?;
    crate::conversion::equal_term(tc, btyp1, rhs2, rhs)?;
    Ok(t)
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
    let Some((x, rest)) = names.split_first() else {
        return check_expr_cmp(tc, cmp, body, target);
    };
    if x.thing.thing.pattern.is_some() {
        return Err(TCErr::NotImplemented("pattern binder in a lambda"));
    }
    let n = x.thing.thing.name.un_bind().clone();
    let xs = sym(&n.to_arg_name());

    // Does the target already tell us the domain?
    let tgt = crate::reduce::whnf(tc, target.term)?;
    if let Term::Pi(d, cod) = tc.st.terms.term(tgt.ignore()) {
        let di = tc.st.terms.dom(d).info;
        let dh = tc.st.terms.arg_info(di).hiding;
        if common::same_hiding(&dh, &x.info.hiding) {
            // `useTargetType`.
            let a = dom_type(tc, d);
            let argt = is_type_equal_to(tc, typ, a)?;
            // `info <- lambdaModalityCheck dom info`.  Soundness, not cosmetics:
            // `λ x → x` against `(@0 x : A) → A` must bind `x` *erased*, or the
            // guard on the body's `x` never fires.
            let dm = {
                let dinfo = tc.st.terms.dom(d).info;
                tc.st.terms.arg_info(dinfo).modality.clone()
            };
            let xinfo = crate::rules::modality::lambda_modality_check(tc, &dm, &x.info)?;
            let d2 = mk_dom(tc, &xinfo, argt);
            let cod_ty = body_of(tc, cod);
            let v = add_context_var(
                tc,
                Some(n.id),
                CxEntry { name: xs, dom: d2 },
                |tc| check_lambda_binders(tc, cmp, rest, typ, body, cod_ty),
            )?;
            return Ok(tc.st.terms.lam(Tier::Scratch, di, Abs::abs(xs, v)));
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
            return Ok(tc.st.terms.lam(Tier::Scratch, di, Abs::abs(name, v)));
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

    // `dontUseTargetType`: build the function type from the ascribed domain.
    // `argsT <- workOnTypes $ isType_ typ`.
    let argst = crate::rules::modality::work_on_types(tc, |tc| is_type_(tc, typ))?;
    let d = mk_dom(tc, &x.info, argst);
    let di = tc.st.terms.dom(d).info;
    let (t1, v) = add_context_var(tc, Some(n.id), CxEntry { name: xs, dom: d }, |tc| {
        let t1 = new_type_meta(tc)?;
        let v = check_lambda_binders(tc, cmp, rest, typ, body, t1)?;
        crate::monad::TCM::Ok((t1, v))
    })?;
    let target0 = mk_pi(tc, d, xs, t1)?;
    let lam = tc.st.terms.lam(Tier::Scratch, di, Abs::abs(xs, v));
    if common::not_visible(&x.info.hiding) {
        // Upstream does not coerce hidden lambdas; it blocks on a new problem.
        crate::conversion::leq_type(tc, target0, target)?;
        Ok(lam)
    } else {
        crate::conversion::coerce(tc, cmp, lam, target0, target)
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
            let li = tc.st.terms.intern_literal(l);
            let v = tc.st.terms.lit(Tier::Scratch, li);
            crate::conversion::coerce(tc, cmp, v, t2, t)
        }
        QuotedName::Ambiguous => cannot(tc, CannotQuote::Ambiguous),
        QuotedName::NotAName => cannot(tc, CannotQuote::Expression),
    }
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
    check_meta_(tc, i, cmp, t).map(|(_, v)| v)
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
) -> TCM<(Option<agda_syntax::common::MetaId>, TermId)> {
    match i.number {
        // A fresh meta.
        None => {
            let (m, v) = crate::meta_vars::new_value_meta(tc, t)?;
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
    let (m, v) = check_meta_(tc, &q.info, cmp, t)?;
    if let Some(m) = m {
        crate::meta_vars::connect_interaction_point(tc, q.id, m);
    }
    Ok(v)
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
    let e = scoped_expr(&arg.thing.thing);
    // Ulf, #2172: an explicitly written `_` or `?` in argument position is
    // always solved by unification, whatever the domain's hiding says.
    match e {
        a::Expr::Underscore(i) => check_meta(tc, i, Comparison::CmpLeq, t),
        a::Expr::QuestionMark(q) => check_question_mark(tc, q, Comparison::CmpLeq, t),
        _ => check_expr(tc, e, t),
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
    tc.trace_call(Call::CheckExpr, |tc| {
        let e = scoped_expr(e0);
        // Upstream reduces the type here *only* to decide whether to insert a
        // hidden lambda; issue #4125 says not to use the reduced type for
        // anything else.
        let t_red = crate::reduce::whnf(tc, t.term)?;
        let t_reduced = Type {
            sort: t.sort,
            term: t_red.ignore(),
        };
        // `unfoldInlined =<< …` (`Rules/Term.hs:1500`).
        let v = try_insert_hidden_lambda(tc, cmp, e, t, t_reduced)?;
        unfold_inlined(tc, v)
    })
}

/// `tryInsertHiddenLambda`.
fn try_insert_hidden_lambda(
    tc: &mut Tc<'_>,
    cmp: Comparison,
    e: &a::Expr,
    t: Type,
    t_reduced: Type,
) -> TCM<TermId> {
    if let Term::Pi(d, cod) = tc.st.terms.term(t_reduced.term) {
        let di = tc.st.terms.dom(d).info;
        let h = tc.st.terms.arg_info(di).hiding;
        if common::not_visible(&h) && !hidden_lambda_or_hole(&h, e) {
            // #3019/#4170: do not insert implicits into the arguments of an
            // existing meta — unless the expression is definitely an
            // introduction, in which case skipping would dead-end.
            if tc.env.flags.expand_last() || definitely_introduction(e) {
                let name = cod.name;
                let cod_ty = body_of(tc, cod);
                let v = add_context_var(tc, None, CxEntry { name, dom: d }, |tc| {
                    check_expr_cmp(tc, cmp, e, cod_ty)
                })?;
                return Ok(tc.st.terms.lam(Tier::Scratch, di, Abs::abs(name, v)));
            }
        }
    }
    check_expr_body(tc, cmp, e, t)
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
            check_let_bindings(tc, &bs, |tc| check_expr_cmp(tc, cmp, &l.body, t))
        }

        a::Expr::Lam(l) => match &l.binding {
            a::LamBinding::DomainFull(b) => check_lambda(tc, cmp, b, &l.body, t),
            a::LamBinding::DomainFree(b) => {
                // `domainFree`: a binder with no ascribed type is one with `_`.
                let tb = a::mk_t_bind(
                    agda_syntax::position::HasRange::range(&b.binder),
                    agda_utils::List1::singleton(b.binder.clone()),
                    a::Expr::underscore(),
                );
                check_lambda(tc, cmp, &tb, &l.body, t)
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

        a::Expr::WithApp(_) => Err(TCErr::NotImplemented("type checking of with application")),

        // `A.Rec _ fs -> checkRecordExpression cmp fs e t ConORec`.
        a::Expr::Rec(r) => crate::rules::record::check_record_expression(
            tc,
            &r.assigns,
            e,
            t,
            common::ConOrigin::ConORec,
        ),
        // `A.RecUpdate kwr ei recexpr fs -> checkRecordUpdate cmp kwr ei recexpr fs e t`.
        //
        // `checkRecordUpdate` desugars to an `A.Rec` whose omitted visible
        // fields are filled with `p name` for the bound old value — so it
        // never reaches [`super::record::insert_missing_fields`]'s refusal —
        // but the desugaring needs `addLetBinding` of a *fresh* name at the
        // record type, and `orderFieldsWarn` with a `Nothing` filler whose
        // spurious-field arm is a warning this port cannot spell.  Left
        // refused; it is a strictly smaller piece of work now that the `A.Rec`
        // arm below it exists.
        a::Expr::RecUpdate(_) => Err(TCErr::NotImplemented(
            "record update expression (Rules/Term.hs checkRecordUpdate)",
        )),
        a::Expr::RecWhere(_) | a::Expr::RecUpdateWhere(_) => {
            Err(TCErr::NotImplemented("record where expression"))
        }
        a::Expr::AbsurdLam(_) => Err(TCErr::NotImplemented("absurd lambda (needs Rules/LHS.hs)")),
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
        // `cmp` is not passed on: upstream threads it only into the
        // `postponeTypeCheckingProblem_` that this port refuses instead, and
        // the returned `Def qname args` is at exactly `t` by construction, so
        // there is no coercion for a `Comparison` to steer.
        a::Expr::ExtendedLam(l) => crate::rules::def::check_extended_lambda(tc, l, t),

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
        a::Expr::App(app) if matches!(scoped_expr(&app.fun), a::Expr::QuoteTerm(_)) => {
            Err(TCErr::NotImplemented(
                "quoteTerm (TypeChecking/Quote.hs quotingKit: AGDATERM and ~40 \
                 sibling builtins are unbound)",
            ))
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
        // and `A.Unquote{} -> unquoteError NakedUnquote`.  Both stay refusals
        // rather than errors: this build has no `CannotQuoteTerm` constructor
        // (see the note on `TypeError::CannotQuote`) and no `unquote` at all,
        // so naming either tag would be claiming a verdict the build cannot
        // reach by the route upstream reaches it.
        a::Expr::QuoteTerm(_) => Err(TCErr::NotImplemented(
            "quoteTerm (TypeChecking/Quote.hs quotingKit: AGDATERM and ~40 \
             sibling builtins are unbound)",
        )),
        a::Expr::Unquote(_) => Err(TCErr::NotImplemented(
            "unquote (TypeChecking/Unquote.hs: the TC monad is not interpreted)",
        )),
        a::Expr::PatternSyn(_) => Err(TCErr::NotImplemented("pattern synonym in a term")),
        a::Expr::Macro(_) => Err(TCErr::NotImplemented("macro")),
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
    let e = scoped_expr(e0);
    let (hd, args) = app_view_m(tc, e)?;
    if is_def_or_var(&hd) {
        let args: Vec<&NamedArg<a::Expr>> = args.iter().map(AsRef::as_ref).collect();
        return crate::rules::application::infer_application(tc, &hd, &args);
    }
    drop(args);
    let t = new_type_meta(tc)?;
    let v = check_expr_cmp(tc, Comparison::CmpEq, e, t)?;
    Ok((v, t))
}

/// `defOrVar`.
fn is_def_or_var(e: &a::Expr) -> bool {
    matches!(
        scoped_expr(e),
        a::Expr::Var(_)
            | a::Expr::Def_(_)
            | a::Expr::Proj(_)
            | a::Expr::Con(_)
            | a::Expr::QuestionMark(_)
            | a::Expr::Underscore(_)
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
/// long as the source line, not bounded by anything, and PORTING.md forbids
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
        .and_then(|d| tc.st.definition(d))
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
    type_error(tc, TypeError::NoSuchName(qid))
}


/* -------------------------------------------------------------------------- */
/* unfoldInlined                                                              */
/* -------------------------------------------------------------------------- */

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
        let Term::Def(f, _) = tc.st.terms.term(v) else {
            return Ok(v);
        };
        let f = f;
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
