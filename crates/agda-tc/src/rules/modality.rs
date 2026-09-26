//! `Agda.TypeChecking.Monad.Modality` and the usability guards it exists for.
//!
//! # What this is for
//!
//! Pfenning-style compile-time irrelevance, McBride-style run-time erasure,
//! cohesion and the polarity modality are all enforced in exactly one place:
//! four `unless (usable…)` guards on a **variable use**
//! (`Rules/Application.hs`'s `inferHead`, lines 307–321 of Agda 2.9.0), plus
//! `checkModality` on a **definition use** (`inferDef`).  Without them the
//! checker accepts `bad : (@irr x : A) → A; bad x = x`, which is a proof of
//! `A` from nothing — a *wrong accept*, the worst failure mode a checker has.
//!
//! Both halves are here: [`check_variable_modality`] and
//! [`check_definition_modality`].  The second arrived with `Rules/Decl`,
//! because it needs
//! [`Definition::modality`](crate::monad::state::Definition::modality), which
//! only `checkAxiom` can populate; until then `inferDef` was marked
//! `# KNOWN UNSOUND` and accepted `postulate .a : A; bad = a`.
//!
//! A guard is only meaningful if the thing it tests is maintained, which means
//! the other half of upstream's machinery has to be here too:
//!
//! * [`apply_modality_to_context`] — `applyModalityToContext'`
//!   (`Monad/Modality.hs:186`).  Going *into* an `m`-modal position
//!   left-divides every context entry by `m` and composes `m` into the
//!   judgement.  Without it an irrelevant variable could never be used even in
//!   an irrelevant argument, and every `@irr` program would be rejected.
//! * [`work_on_types`] — `workOnTypes'` (`Monad/Modality.hs:65`).  A *type* is
//!   checked at quantity `0`, so an erased variable is usable in a type.
//!   Without it `id0 : (@0 A : Set) → A → A` would be rejected, and upstream
//!   accepts it (`test/Succeed`, and checked by hand against `agda` 2.9.0).
//!
//! # Faithfulness
//!
//! `usableRelevance`, `usableQuantity`, `usableCohesion` and `usablePolarity`
//! are *not* re-implemented here: `agda-syntax`'s `common::{relevance,
//! quantity, cohesion, polarity}` already port them, together with the partial
//! orders (`moreRelevant`, `moreQuantity`, `moreCohesion`, `morePolarity'`)
//! and the left divisions (`inverseCompose*`) they are defined from.  This
//! module calls them.
//!
//! # Deviations from the Haskell original
//!
//! * **The division is recorded on the variable stack, not on the context's
//!   `Dom`s.**  See [`crate::rules::VarEntry`] for why, and for what the
//!   difference can be observed by.
//! * **The rewrite-rule half of `applyDomToContext` is not here.**  Upstream's
//!   `applyDomToContext` is `applyDomToContext' (rewDom d)` followed by
//!   `applyModalityToContext d`; the first half installs a *local rewrite
//!   rule*, which is `--rewriting` and a later wave.  Only the modality half is
//!   ported, and [`apply_dom_to_context`] is named for what it does.
//! * **`workOnTypes` does not set `eWorkingOnTypes` or run
//!   `typeLevelReductions`**, because neither field exists yet; and the
//!   `--experimental-irrelevance` branch is omitted, as the option is off.
//! * **The context is rebuilt only when the division changes something.**
//!   Upstream `fmap`s over a lazy list and pays nothing for the entries it does
//!   not force; Rust would pay eagerly, and `work_on_types` runs on every type.
//!   The test is `==` on [`Modality`], which for the polarity component
//!   compares the *annotation* only — so a division that changes only a
//!   `PolarityModality::lock` is not observed.  No ported guard reads `lock`.
//!
//! # The Mikan fork
//!
//! Mikan deletes modalities, erasure and cohesion wholesale (`dialect.rs`'s
//! `modalities`, `erasure`, `cohesion`, `polarity_modality` switches), so all
//! four guards are vacuously true there.  That is a **runtime policy read**,
//! [`DialectPolicy`](crate::dialect::DialectPolicy), never a `#[cfg]`: the
//! `ArgInfo` fields exist in both dialects (PORTING.md rule 1), and the policy
//! is what keeps them at their defaults.  PORTING.md rules 2 and 3 outrank
//! `TYPECHECKER-DESIGN`, which is wrong on this point.

use std::rc::Rc;

use agda_syntax::abstract_syntax as a;
use agda_syntax::common::{
    self, ArgInfo, Modality, ModalPolarity, PolarityModality, Quantity, Relevance,
};

use crate::monad::base::{Tc, TypeError, TCM};
use crate::rules::{type_error, VarEntry, VarStack};
use crate::syntax_internal::DomId;

/* -------------------------------------------------------------------------- */
/* Going into a modal position                                                */
/* -------------------------------------------------------------------------- */

/// `applyModalityToContext`: left-divide the context by `m`, and compose `m`
/// into the judgement.
///
/// Upstream, `Monad/Modality.hs`:
///
/// ```haskell
/// applyModalityToContext' m e =
///   e & over eContext     (fmap $ inverseApplyModalityButNotQuantity m)
///     & over eLetBindings (Map.map . fmap . onLetBindingType $ inverseApplyModalityButNotQuantity m)
///     & over eRelevance               (composeRelevance (getRelevance m))
///     & over eQuantityZeroHardCompile (composeQuantity  (getQuantity m))
/// ```
///
/// Note which halves go where: *quantity* is **not** divided in the context —
/// it accumulates in the judgement instead, and the guard compares the two.
/// That is McBride's flat rule, and it is why
/// [`check_variable_modality`]'s quantity case looks different from the other
/// three.
pub fn apply_modality_to_context<R>(
    tc: &mut Tc<'_>,
    m: &Modality,
    k: impl FnOnce(&mut Tc<'_>) -> R,
) -> R {
    // `noinlineEqModality m unitModality -> ret act`: the unit does nothing.
    if !tc.st.policy().modalities || common::noinline_eq_modality(m, &common::unit_modality()) {
        return k(tc);
    }
    let vars = divide_vars(&tc.env.vars, m);
    let m = m.clone();
    tc.scoped(
        |e| {
            if let Some(vs) = vars {
                e.vars = vs;
            }
            let cold = Rc::make_mut(&mut e.cold);
            cold.modality.relevance =
                common::compose_relevance(&m.relevance, &cold.modality.relevance);
            cold.modality.quantity =
                common::compose_quantity(&m.quantity, &cold.modality.quantity);
        },
        k,
    )
}

/// `applyDomToContext`, modality half: the domain of the `Pi` we are checking
/// an argument against says what modal position the argument is in.
pub fn apply_dom_to_context<R>(
    tc: &mut Tc<'_>,
    d: DomId,
    k: impl FnOnce(&mut Tc<'_>) -> R,
) -> R {
    let m = {
        let info = tc.st.terms.dom(d).info;
        tc.st.terms.arg_info(info).modality.clone()
    };
    apply_modality_to_context(tc, &m, k)
}

/// `applyQuantityToJudgement`: compose `q` into the judgement's quantity,
/// leaving the context alone.
pub fn apply_quantity_to_judgement<R>(
    tc: &mut Tc<'_>,
    q: &Quantity,
    k: impl FnOnce(&mut Tc<'_>) -> R,
) -> R {
    if !tc.st.policy().modalities {
        return k(tc);
    }
    let q = q.clone();
    tc.scoped(
        |e| {
            let cold = Rc::make_mut(&mut e.cold);
            cold.modality.quantity = common::compose_quantity(&q, &cold.modality.quantity);
        },
        k,
    )
}

/// `applyCohesionToContext`: left-divide the context's cohesion by `c`.
///
/// Cohesion does not apply to the judgement — upstream says so in as many
/// words (`Monad/Modality.hs:138`).
pub fn apply_cohesion_to_context<R>(
    tc: &mut Tc<'_>,
    c: common::Cohesion,
    k: impl FnOnce(&mut Tc<'_>) -> R,
) -> R {
    if !tc.st.policy().modalities || c == common::Cohesion::Continuous {
        return k(tc);
    }
    let mut m = common::unit_modality();
    m.cohesion = c;
    // Only the cohesion component is non-unit, so the judgement update in
    // `apply_modality_to_context` is the identity on both of its fields.
    apply_modality_to_context(tc, &m, k)
}

/// `workOnTypes`: we are checking a *type*, so nothing in it is run.
///
/// ```haskell
/// workOnTypes' experimental
///   = applyWhen experimental (modifyContextInfo $ mapRelevance irrelevantToShapeIrrelevant)
///   . applyQuantityToJudgement zeroQuantity
///   . applyPolarityToContext (withStandardLock UnusedPolarity)
///   . typeLevelReductions
///   . localTC (set eWorkingOnTypes True)
/// ```
///
/// This is what makes `id0 : (@0 A : Set) → A → A` legal: the *type* is checked
/// at quantity `0`, where an erased variable is usable, while the *body* is
/// checked at quantity `ω`, where it is not.
///
/// # `--experimental-irrelevance` is not implemented, and it is measurable
///
/// The first line, `applyWhen experimental (modifyContextInfo $ mapRelevance
/// irrelevantToShapeIrrelevant)`, turns `Irrelevant` context entries into
/// `ShapeIrrelevant` while a type is being checked, which lets an irrelevant
/// variable appear in a *shape-irrelevant* (`..`) position.  The pragma options
/// are not threaded into `TCState` in this wave, so the branch is omitted, and
/// the flag is off by default upstream.
///
/// Two files in `~/agda/test/Succeed` turn it on and are therefore rejected
/// here: `IrrelevantDataParameter.agda` (2 units) and `ShapeIrrelevantIndex.agda`
/// (1 unit).  This was checked rather than assumed — with the flag *removed*,
/// `agda` 2.9.0 rejects the same declarations with the same message
/// (`[VariableIsIrrelevant] Variable n is declared irrelevant, so it cannot be
/// used here`).  So the direction is over-rejection under the default flags,
/// never over-acceptance, and the fix is one `if` here once `optExperimental‐
/// Irrelevance` exists.
pub fn work_on_types<R>(tc: &mut Tc<'_>, k: impl FnOnce(&mut Tc<'_>) -> R) -> R {
    // `localTC (set eWorkingOnTypes True)` is unconditional upstream, so it is
    // set on the Mikan branch too, even though that branch skips the modality
    // half.
    if !tc.st.policy().modalities {
        return tc.scoped(
            |e| Rc::make_mut(&mut e.cold).working_on_types = true,
            k,
        );
    }
    let pol = common::with_standard_lock(ModalPolarity::UnusedPolarity);
    let vars = divide_vars_polarity(&tc.env.vars, pol);
    tc.scoped(
        |e| {
            if let Some(vs) = vars {
                e.vars = vs;
            }
            let cold = Rc::make_mut(&mut e.cold);
            cold.working_on_types = true;
            cold.modality.quantity =
                common::compose_quantity(&common::zero_quantity(), &cold.modality.quantity);
        },
        k,
    )
}

/* -------------------------------------------------------------------------- */
/* Dividing the variable stack                                                */
/* -------------------------------------------------------------------------- */

/// `fmap (inverseApplyModalityButNotQuantity m)` over the context and the
/// `let` bindings.  `None` when nothing changed.
fn divide_vars(
    vars: &Option<Rc<VarStack>>,
    m: &Modality,
) -> Option<Option<Rc<VarStack>>> {
    rebuild(vars, |mo| {
        let mut mo = mo.clone();
        common::inverse_apply_modality_but_not_quantity(m, &mut mo);
        mo
    })
}

/// `applyPolarityToContextOnly`.
fn divide_vars_polarity(
    vars: &Option<Rc<VarStack>>,
    pol: PolarityModality,
) -> Option<Option<Rc<VarStack>>> {
    rebuild(vars, |mo| {
        let mut mo = mo.clone();
        common::inverse_apply_polarity(pol, &mut mo);
        mo
    })
}

/// Rebuild the stack with `f` applied to every entry's modality, or `None` if
/// `f` is the identity on all of them.
///
/// O(n) in the context depth, as upstream's `fmap` over `eContext` is.  The
/// early exit is the deviation documented in the module header.
fn rebuild(
    vars: &Option<Rc<VarStack>>,
    f: impl Fn(&Modality) -> Modality,
) -> Option<Option<Rc<VarStack>>> {
    let entries = VarStack::to_vec(vars);
    let mut out_entries: Vec<VarEntry> = Vec::with_capacity(entries.len());
    let mut changed = false;
    for e in &entries {
        let (old, mut e2) = match e {
            VarEntry::Bound { name, modality } => (
                modality.clone(),
                VarEntry::Bound {
                    name: *name,
                    modality: modality.clone(),
                },
            ),
            VarEntry::Let {
                name,
                value,
                ty,
                modality,
            } => (
                modality.clone(),
                VarEntry::Let {
                    name: *name,
                    value: *value,
                    ty: *ty,
                    modality: modality.clone(),
                },
            ),
        };
        let new_m = f(&old);
        if !common::noinline_eq_modality(&new_m, &old) {
            changed = true;
        }
        match &mut e2 {
            VarEntry::Bound { modality, .. } | VarEntry::Let { modality, .. } => *modality = new_m,
        }
        out_entries.push(e2);
    }
    if !changed {
        return None;
    }
    // `to_vec` is innermost-first; rebuild outermost-first.
    let mut out: Option<Rc<VarStack>> = None;
    for e in out_entries.into_iter().rev() {
        out = Some(VarStack::push(&out, e));
    }
    Some(out)
}

/* -------------------------------------------------------------------------- */
/* The guards                                                                 */
/* -------------------------------------------------------------------------- */

/// The four `unless (usable …)` guards of `inferHead` (`Rules/Application.hs`
/// 307–321), in upstream's order:
///
/// ```haskell
/// unless (usableRelevance a) $ typeError $ VariableIsIrrelevant x
/// unlessM ((getQuantity a `moreQuantity`) <$> viewTC eQuantity) $
///   typeError $ VariableIsErased x
/// unless (usableCohesion a) $
///   typeError $ VariableIsOfUnusableCohesion x (getCohesion a)
/// unless (usablePolarity a) $
///   typeError $ VariableIsOfUnusablePolarity x (getModalPolarity a)
/// ```
///
/// `a` is the (divided) context entry; `eQuantity` is the judgement's.
///
/// # Error representation
///
/// Upstream has four `TypeError` constructors for these, and **so does this
/// port now**: `VariableIsIrrelevant`, `VariableIsErased`,
/// `VariableIsOfUnusableCohesion` and `VariableIsOfUnusablePolarity`, the
/// change PORTING.md rule 5's `(ErrorName, Dialect)` catalogue wants.  They
/// used to be `GenericError`s carrying upstream's exact message text, which
/// `agda-cli` will not print a tag for, so `Fail/IrrelevantFin` and the rest
/// of the irrelevance goldens were rejected *correctly* and reported as
/// "unsupported".  The guards below are untouched; only the envelope changed.
/// The interned spelling of a variable, for the error payloads below.
///
/// Upstream's four `VariableIs…` constructors carry the whole `A.Name`.  Here
/// they carry the identifier only: see the note on [`TypeError`] for why the
/// rest would be retained and never read.  `Display for A.Name` is the
/// concrete spelling of *this* occurrence, which is what the message prints.
fn var_name(x: &a::name::Name) -> agda_utils::Symbol {
    agda_utils::intern(&x.to_string())
}

/// The interned id of a definition's name, for the `DefinitionIs…` payloads.
fn qname(tc: &mut Tc<'_>, x: &a::name::QName) -> crate::syntax_internal::QNameId {
    tc.st.terms.intern_qname(x.clone())
}

pub fn check_variable_modality(
    tc: &mut Tc<'_>,
    x: &a::name::Name,
    m: &Modality,
) -> TCM<()> {
    // Mikan has no modalities at all: the guards are vacuous, by policy and
    // not by `#[cfg]`.
    if !tc.st.policy().modalities {
        return Ok(());
    }

    // `VariableIsIrrelevant`.
    if !common::usable_relevance(&m.relevance) {
        return type_error(tc, TypeError::VariableIsIrrelevant(var_name(x)));
    }

    // `VariableIsErased`.  Conor McBride style: the quantity *available* for
    // `x` must be at least the quantity *required* by the position we are in.
    // Note this compares against the judgement, not against the unit — the
    // context is not divided by quantity (`…ButNotQuantity`).
    if tc.st.policy().erasure {
        let want = tc.env.cold.modality.quantity.clone();
        if !common::more_quantity(&m.quantity, &want) {
            return type_error(tc, TypeError::VariableIsErased(var_name(x)));
        }
    }

    // `VariableIsOfUnusableCohesion`.
    if tc.st.policy().cohesion && !common::usable_cohesion(&m.cohesion) {
        return type_error(tc, TypeError::VariableIsOfUnusableCohesion(var_name(x)));
    }

    // `VariableIsOfUnusablePolarity`.
    if tc.st.policy().polarity_modality && !common::usable_polarity(&m.polarity) {
        return type_error(tc, TypeError::VariableIsOfUnusablePolarity(var_name(x)));
    }

    Ok(())
}

/// `checkModality x d` (`TypeChecking/Modalities.hs`): the *definition*-use
/// guard, the counterpart of [`check_variable_modality`].
///
/// ```haskell
/// checkRelevance' x def = case getRelevance def of
///   Relevant{} -> return Nothing
///   drel -> do
///     let isProj = theDef def ^. funProj
///     ifM (pure isProj `and2M` (not . optIrrelevantProjections <$> pragmaOptions))
///       {-then-} (return $ Just $ ProjectionIsIrrelevant x)
///       {-else-} $ do
///         rel <- viewTC eRelevance
///         return $ boolToMaybe (not $ drel `moreRelevant` rel) $ DefinitionIsIrrelevant x
///
/// checkQuantity' x def = case getQuantity def of
///   Quantityω{} -> return Nothing
///   dq -> do
///     q <- viewTC eQuantityZeroHardCompile
///     return $ boolToMaybe (not $ dq `moreQuantity` q) $ DefinitionIsErased x
/// ```
///
/// # Why this took a new field, and why it was a wrong accept until it landed
///
/// The rule is four lines; the blocker was that
/// [`Definition`](crate::monad::state::Definition) had no `defArgInfo`, so
/// there was nothing to test.  With nothing to test,
///
/// ```agda
/// postulate
///   A : Set
///   .a : A          -- or  @0 a : A
/// bad : A
/// bad = a
/// ```
///
/// was **accepted** — a proof of `A` from nothing — where `agda` 2.9.0 reports
/// `[DefinitionIsIrrelevant]` / `[DefinitionIsErased]`.
/// [`Definition::modality`](crate::monad::state::Definition::modality) is that
/// field; [`crate::rules::decl::check_axiom`] populates it.
///
/// # Two deviations, both in the over-rejecting direction
///
/// * **`--irrelevant-projections` is not implemented.**  It is off by default
///   upstream, so the `then` branch is taken unconditionally for an irrelevant
///   projection: `ProjectionIsIrrelevant`, never an accept.  When pragma
///   options land this becomes one `&&`.
/// * The errors are upstream's own `DefinitionIsIrrelevant`,
///   `DefinitionIsErased` and `ProjectionIsIrrelevant`, for the reason given
///   on [`check_variable_modality`].
pub fn check_definition_modality(
    tc: &mut Tc<'_>,
    x: &a::name::QName,
    d: &Modality,
    is_projection: bool,
) -> TCM<()> {
    if !tc.st.policy().modalities {
        return Ok(());
    }

    // `checkRelevance'`.  A `Relevant` definition may be used anywhere.
    if !common::is_relevant(&d.relevance) {
        if is_projection {
            // `--irrelevant-projections` is off, so this is unconditional.
            let q = qname(tc, x);
            return type_error(tc, TypeError::ProjectionIsIrrelevant(q));
        }
        let want = tc.env.cold.modality.relevance.clone();
        if !common::more_relevant(&d.relevance, &want) {
            let q = qname(tc, x);
            return type_error(tc, TypeError::DefinitionIsIrrelevant(q));
        }
    }

    // `checkQuantity'`.  An `ω` definition may be used anywhere.
    if tc.st.policy().erasure && !matches!(d.quantity, Quantity::Quantityω(_)) {
        let want = tc.env.cold.modality.quantity.clone();
        if !common::more_quantity(&d.quantity, &want) {
            let q = qname(tc, x);
            return type_error(tc, TypeError::DefinitionIsErased(q));
        }
    }

    Ok(())
}

/* -------------------------------------------------------------------------- */
/* Lambda binders                                                             */
/* -------------------------------------------------------------------------- */

/// `lambdaModalityCheck` (`Rules/Term.hs:707`): reconcile the modality the user
/// wrote on a lambda binder with the one the function type demands.
///
/// > If lambda has no user-given modality, copy that of function type.
///
/// This is load-bearing for soundness, not merely for error messages: the
/// binder's modality is what goes into the context, and `λ x → x` checked
/// against `(@0 x : A) → A` must bind `x` **erased**, not at the lambda's
/// default `ω`, or the guard on the body's `x` never fires.
///
/// Upstream also has `lambdaAnnotationCheck`; `Annotation` (the lock) is not
/// tested by any usability guard, so it is copied wholesale along with the rest
/// of the `ArgInfo` and not compared.
pub fn lambda_modality_check(
    tc: &mut Tc<'_>,
    dom: &Modality,
    info: &ArgInfo,
) -> TCM<ArgInfo> {
    let mut out = info.clone();
    if !tc.st.policy().modalities {
        return Ok(out);
    }
    let def = common::default_modality();

    // `lambdaIrrelevanceCheck`.
    if info.modality.relevance == def.relevance {
        out.modality.relevance = dom.relevance.clone();
    } else if !common::same_relevance(&dom.relevance, &info.modality.relevance) {
        return type_error(tc, TypeError::WrongIrrelevanceInLambda);
    }

    // `lambdaQuantityCheck`: note the test is `noUserQuantity`, not equality
    // with the default — `@ω` written by hand is a user annotation.
    if common::no_user_quantity(&info.modality.quantity) {
        out.modality.quantity = dom.quantity.clone();
    } else if !common::same_quantity(&dom.quantity, &info.modality.quantity) {
        return type_error(tc, TypeError::WrongQuantityInLambda);
    }

    // `lambdaCohesionCheck`.
    if info.modality.cohesion == def.cohesion {
        out.modality.cohesion = dom.cohesion;
    } else if !common::same_cohesion(dom.cohesion, info.modality.cohesion) {
        return type_error(tc, TypeError::WrongCohesionInLambda);
    }

    // `lambdaPolarityCheck`.
    if info.modality.polarity == def.polarity {
        out.modality.polarity = dom.polarity;
    } else if !common::same_polarity(dom.polarity, info.modality.polarity) {
        return type_error(tc, TypeError::WrongPolarityInLambda);
    }

    Ok(out)
}

/* -------------------------------------------------------------------------- */
/* --no-irrelevance                                                           */
/* -------------------------------------------------------------------------- */

/// `checkIrrelevanceAllowed` (`TypeChecking/Irrelevance.hs:95`).
///
/// ```haskell
/// checkIrrelevanceAllowed :: LensRelevance a => a -> TCM ()
/// checkIrrelevanceAllowed x = unlessM isIrrelevanceEnabled $
///   when (isIrrelevant x) $ typeError NeedOptionIrrelevance
/// ```
///
/// `isIrrelevanceEnabled` is `optIrrelevance`, which is `WithDefault 'True`:
/// this function is a no-op on every run that does not pass
/// `--no-irrelevance`, and the option is the whole of its guard.  That is
/// what makes honouring `--no-irrelevance` a change that can only *reject*
/// more, never accept more, and it is why the guard is written as a test on
/// the option rather than on the dialect — `DialectPolicy::modalities` is a
/// different question (does this dialect *have* modalities at all) and
/// `check_variable_modality` above reads that one.
///
/// # Deviation from the Haskell original: where it is called
///
/// Upstream has six call sites and this port has five, because two of
/// upstream's three `checkLetBinding'` arms are `TCErr::NotImplemented` here.
/// The five, against upstream's:
///
/// | upstream | here |
/// |---|---|
/// | `Rules/Decl.hs:608` (`checkAxiom`, after `rel <- max … eRelevance`) | `rules::decl::check_axiom` |
/// | `Rules/Term.hs:328` (inside `checkDomain`, `checkAllIrrelevanceAllowed xs`) | `rules::term::check_domain` |
/// | `Rules/Term.hs:545` (`checkLambda'`) | `rules::term::check_lambda` |
/// | `Rules/Term.hs:1996` (`checkLetBinding' A.LetBind`) | `rules::term::check_let_binding` |
/// | `Rules/Term.hs:2007` (`checkLetBinding' A.LetAxiom`) | `rules::term::check_let_binding` |
/// | `Rules/Term.hs:2020` (`checkLetBinding' A.LetPatBind`) | not reached: the arm is `NotImplemented` |
///
/// `checkDomain` is the interesting one.  Upstream calls
/// `checkAllIrrelevanceAllowed xs` on the *list* of names sharing one domain;
/// this port's `check_domain` is called once per name (that is what
/// `namedBindsToTel1`'s raising forces), so the per-name test here is
/// `any isIrrelevant` unrolled, and it sees exactly the same annotations.
pub fn check_irrelevance_allowed(tc: &mut Tc<'_>, r: &Relevance) -> TCM<()> {
    if tc.st.pragma_options().irrelevance_enabled() {
        return Ok(());
    }
    if common::is_irrelevant(r) {
        return type_error(tc, TypeError::NeedOptionIrrelevance);
    }
    Ok(())
}

/// [`check_irrelevance_allowed`] on an [`ArgInfo`], which is how four of the
/// five call sites have it.
pub fn check_arg_irrelevance_allowed(tc: &mut Tc<'_>, info: &ArgInfo) -> TCM<()> {
    check_irrelevance_allowed(tc, &info.modality.relevance)
}
