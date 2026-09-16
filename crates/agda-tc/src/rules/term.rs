//! `Agda.TypeChecking.Rules.Term`: `checkExpr` and friends.
//!
//! # Coverage
//!
//! What [`check_expr`] handles: variables, `let`-bound names, defined
//! constants, constructors, literals (when the `BUILTIN` name is findable —
//! see [`lit_type`]), `Set`/`Prop`/`SSet` at every size and with a level
//! argument, `_` and `?`, application, lambda (domain-free and domain-full,
//! single- and multi-binder, with implicit insertion), `Pi`, `Fun`, `let`,
//! `.e` under an irrelevant context, and the **pattern-matching lambda**
//! (`λ where`, [`check_extended_lambda`]).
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
            check_lambda_binders(tc, cmp, &names, &tb.ty, body, target)
        }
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
/// # Deviation from the Haskell original
///
/// Upstream asks the `BUILTIN` table.  `Monad/Builtin.hs` is unported, so this
/// looks the name up in the `QName` intern table by its fully qualified path.
/// The scan is linear, which is acceptable because it runs once per literal and
/// literals are rare; it becomes a hash lookup when the builtin table lands.
pub fn lit_type(tc: &mut Tc<'_>, l: &Literal) -> TCM<Type> {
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
        try_insert_hidden_lambda(tc, cmp, e, t, t_reduced)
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
        a::Expr::ExtendedLam(el) => check_extended_lambda(tc, el, t),
        a::Expr::Quote(_) | a::Expr::QuoteTerm(_) | a::Expr::Unquote(_) => {
            Err(TCErr::NotImplemented("reflection"))
        }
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
/* Extended lambdas                                                           */
/* -------------------------------------------------------------------------- */

/// `checkExtendedLambda cmp i di erased qname cs e t`.
///
/// ```haskell
/// checkExtendedLambda cmp i di erased qname cs e t = do
///   mod <- currentModality
///   when (isErased erased && not (hasQuantity0 mod)) $ typeError LambdaIsErased
///   setModeUnlessInHardCompileTimeMode erased do
///     solveSizeConstraints DontDefaultToInfty
///     lamMod <- inFreshModuleIfFreeParams currentModule
///     t <- instantiateFull t
///     ifBlocked t (\ m t' -> postponeTypeCheckingProblem_ $ CheckExpr cmp e t') \ _ t -> do
///       j   <- currentOrFreshMutualBlock
///       mod <- currentModality
///       let info = setModality mod defaultArgInfo
///       args <- getContextArgs
///       abstract (A.defAbstract di) do
///         addConstant qname =<< ... emptyFunction ... { defMutual = j }
///         checkFunDef' t info (Just $ ExtLamInfo lamMod False empty) di qname $
///           List1.toList cs
///         whenNothingM (viewTC eMutualBlock) $ checkIApplyConfluence_ qname
///         return $! Def qname $! map' Apply args
/// ```
///
/// # The pattern-matching lambda is a *definition*, and is checked as one
///
/// The scope checker has already turned `λ where { ps → e; … }` into a
/// generated private name plus a clause list
/// ([`agda_syntax::translation::concrete_to_abstract`]'s
/// `scope_check_extended_lam`); this function is the half that was missing —
/// it gives that name a type and runs the ordinary function-definition
/// machinery over the clauses.  In particular it goes through
/// [`super::def::check_fun_def_s`], which is what makes the generated
/// definition **coverage-checked** like any other, and `add_definition` files
/// it under the ambient mutual block, which is what makes it
/// **termination-checked** by [`super::decl::check_termination`] when the
/// block closes.  Both obligations are pinned by `scripts/do-let-oracle.sh`'s
/// `RejExtLamPartial` and `RejExtLamNonTerminating`.
///
/// # What is refused rather than approximated
///
/// * **`ifBlocked t → postponeTypeCheckingProblem_`.**  There is no
///   `CheckExpr` constraint in this port, so a target type still blocked on a
///   meta cannot be parked.  It is not special-cased either: the clauses are
///   checked against it and the left-hand-side checker reports what it finds,
///   which rejects rather than guessing.  That is the over-rejecting
///   direction (upstream would retry later and might succeed).
///
///   This is also why there is no `cmp` parameter.  Upstream's `cmp` reaches
///   exactly one expression — the `CheckExpr cmp e t'` it parks — and
///   `checkFunDef'` below never sees it.  With no postponement there is
///   nothing left for it to do, so it is not threaded rather than being
///   threaded and ignored.
/// * **`inFreshModuleIfFreeParams`** (Agda issue #2883) and the whole
///   `ExtLamInfo` record.  `FunctionData::ext_lam` has no reader anywhere in
///   this port outside serialisation, so filling it in would be a producer
///   with no consumer; the fresh module it would name is only needed to keep
///   *instance* resolution and `--erasure` from confusing two lambdas in a
///   refined section, neither of which reads the field here.  Left `None`,
///   and said out loud rather than silently.
/// * **An erased pattern-matching lambda** (`@0 λ where`), which needs
///   `setModeUnlessInHardCompileTimeMode` — hard-compile-time mode is not
///   ported, so checking the clauses in the ambient (run-time) mode would
///   accept uses of erased variables that upstream rejects.  Refused.
/// * **A non-`Relevant` ambient modality**, for the same reason
///   [`super::def::check_fun_def`] refuses one: `applyModalityToContextFunBody`
///   is not ported, so the clauses would be checked in a context that was
///   never divided.
///
/// # Deviation: the type is the *local* one, and the context is the whole one
///
/// `checkFunDefS` abstracts the definition's stored type over
/// `getContextTelescope`, which for a lambda sitting inside a clause body is
/// the module parameters **plus that clause's pattern variables** — not just
/// the module parameters, which is what [`super::def::check_fun_def`] insists
/// on for a user-written definition.  That is upstream's shape too, and it is
/// consistent because the one and only use site is the `Def qname args` built
/// here, which supplies all of them.  Nothing else can name the definition:
/// the scope checker gave it a name no source file can spell.
///
/// One thing *does* read the difference, and upstream fixed it only in 2.9.0:
/// the coverage checker's checkpoint weakening.  `test/Succeed/Issue8687`
/// says it in its own words — "the auxiliary function of a copattern
/// pattern-lambda is created over the whole context at the lambda, so its
/// checkpoints were shifted too far to the left" — and it is the one corpus
/// case this change moves from `unimplemented` to `[CoverageIssue]` rather
/// than to a pass.  Agda's fix is in `Coverage.hs`, not here; the over-
/// rejection is the safe direction and is named rather than papered over.
///
/// # Not filled in, deliberately: `FunctionData::ext_lam`
///
/// Nothing in this port reads that field outside `serialise`, so setting it
/// would be a producer with no consumer.  Upstream's readers of `ExtLamInfo`
/// — instance search's "is this an extended lambda?" test, and
/// `inFreshModuleIfFreeParams`' refined-section bookkeeping — are not ported.
/// When one of them lands, this is the line that has to change with it.
fn check_extended_lambda(
    tc: &mut Tc<'_>,
    el: &a::expr::ExtendedLam,
    t: Type,
) -> TCM<TermId> {
    // `mod <- currentModality`.
    let modality = tc.env.cold.modality.clone();

    // `when (isErased erased && not (hasQuantity0 mod)) $ typeError LambdaIsErased`,
    // and then the part that would need hard compile-time mode.
    if common::is_erased(&el.erased) {
        return Err(TCErr::NotImplemented(
            "erased pattern-matching lambda \
             (Rules/Term.hs setModeUnlessInHardCompileTimeMode)",
        ));
    }
    if !matches!(modality.relevance, common::Relevance::Relevant(_)) {
        return Err(TCErr::NotImplemented(
            "pattern-matching lambda in an irrelevant or shape-irrelevant position \
             (Rules/Def.hs applyModalityToContextFunBody)",
        ));
    }
    crate::rules::def::refuse_unsupported_def_info(&el.def_info)?;

    // `t <- instantiateFull t`.
    let t = crate::generalize::instantiate_full_ty(tc, t)?;

    // `args <- getContextArgs`, and `cxt` is the telescope those args range
    // over.  Both are read *before* `check_fun_def_s`, which does not change
    // the ambient context but does allocate in the scratch tier.
    let cxt = tc.context_telescope();
    let args = crate::telescope::tele_args(&mut tc.st.terms, Tier::Scratch, &cxt);

    // `checkFunDef' t info (Just $ ExtLamInfo lamMod False empty) di qname $
    //  List1.toList cs`.
    //
    // Borrowed, not cloned: upstream's `List1.toList` is free and this port's
    // `List1` derefs to a slice, so the clause list — a user-sized tree whose
    // derived `Clone` and `Drop` are both structural recursion — never gets a
    // second copy.  `check_fun_def_s` makes the one flat `Vec` it needs, of
    // spine clauses, and says why there.
    let qid = tc.st.terms.intern_qname(el.name.clone());
    crate::rules::def::check_fun_def_s(
        tc,
        &el.def_info,
        &el.name,
        qid,
        &cxt,
        t,
        &modality,
        None,
        el.clauses.as_slice(),
    )?;

    // `return $! Def qname $! map' Apply args`.
    Ok(tc.st.terms.def(Tier::Scratch, qid, &args))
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

