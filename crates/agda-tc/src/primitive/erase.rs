//! `primEraseEquality` (`TypeChecking/Primitive.hs:543`), the one primitive
//! `Agda/Builtin/Equality/Erase.agda` declares, and through it
//! `Agda/Builtin/TrustMe.agda`'s `primTrustMe = primEraseEquality
//! unsafePrimTrustMe`.
//!
//! ```haskell
//! primEraseEquality = do
//!   whenM withoutKOption $
//!     ifM (Lens.getSafeMode <$> commandLineOptions)
//!       {- then -} (warning SafeFlagWithoutKFlagPrimEraseEquality)
//!       {- else -} (warning WithoutKFlagPrimEraseEquality)
//!   eq   <- primEqualityName
//!   eqTy <- defType <$> getConstInfo eq
//!   TelV eqTel eqCore <- telView eqTy
//!   let eqSort = case unEl eqCore of
//!         Sort s -> s
//!         _      -> __IMPOSSIBLE__
//!   t <- let xeqy = pure $ El eqSort $ Def eq $ map Apply $ teleArgs eqTel in
//!        telePi_ (fmap hide eqTel) <$> (xeqy --> xeqy)
//!   refl <- getRefl
//!   return $ PrimImpl t $ primFun __IMPOSSIBLE__ (1 + size eqTel) $ \ ts -> do
//!     let (u, v) = fromMaybe __IMPOSSIBLE__ $ last2 =<< initMaybe ts
//!     (u', v') <- normalise' (u, v)
//!     if u' == v' then redReturn $ refl u else
//!       return $ NoReduction $ map notReduced ts
//! ```
//!
//! # The soundness content
//!
//! The *proof* argument is never inspected: the primitive fires exactly when
//! the two endpoints normalise to the same term, and then `refl u` is a
//! well-typed inhabitant of `u ≡ v` on its own merits.  Otherwise it is
//! stuck.  So `primTrustMe {x = a} {y = b}` at distinct postulates `a`, `b`
//! stays a neutral term and `refl` at that type is `UnequalTerms`, which is
//! what `test/Fail/TrustMe.agda` pins.
//!
//! # Deviations from the Haskell original
//!
//! * The arity, `1 + size eqTel`, depends on the shape of `BUILTIN EQUALITY`
//!   (`test/Succeed/Issue2386BuiltinEqualitySet.agda` binds a three-entry
//!   one), and `crate::reduce::prim_arity` is a static table.  So
//!   `Machine::enter_prim` asks [`arity`] for this one primitive, which is
//!   the same `telView` the type was built from.
//! * `u' == v'` (`instance Eq Term`, `Substitute.hs:1628`) is
//!   [`crate::conversion::syn_eq::syntactic_equal`] on the normal forms.
//!   That check is *stricter* than `Eq Term` in places (it compares
//!   `ArgInfo`s, sorts of `Pi` domains, and below `DontCare`), so it can only
//!   leave stuck a term upstream reduces — over-rejection — and an "equal"
//!   from it is a structural match, i.e. definitional equality, so the `refl`
//!   it licenses is well typed.
//! * `getRefl` runs at reduction time rather than once at declaration,
//!   because the implementation is dispatched by `PrimitiveId` (see the
//!   parent module's deviation note).  [`prim_erase_equality`] still calls it
//!   once at declaration so that a missing `BUILTIN REFL` is raised where
//!   upstream raises it.
//! * The nested `normalise'` grows the stack on demand, as every other
//!   reduction started from inside a primitive does
//!   ([`crate::primitive::cubical::kan`]), so a tower of nested
//!   `primEraseEquality`s cannot overflow it.

use crate::monad::base::{Tc, TCM};
use crate::syntax_internal::{Dom, Elim, Term, TermId, Tier, Type};

use super::PrimitiveImpl;

/// `primEqualityName`, `defType <$> getConstInfo eq` and `telView`: the name
/// of `BUILTIN EQUALITY`, its telescope, and the sort it lands in.
fn eq_telescope(
    tc: &mut Tc<'_>,
) -> TCM<(
    crate::syntax_internal::QNameId,
    crate::syntax_internal::Telescope,
    crate::syntax_internal::SortId,
)> {
    let eq = crate::monad::builtin::prim_equality_name(tc)?;
    let Some(ty) = tc
        .st
        .def_id(eq)
        .and_then(|d| tc.st.definition(d))
        .map(|d| d.ty.get())
    else {
        return crate::monad::base::impossible();
    };
    let (tel, core) = crate::telescope::tele_view_up_to_m(tc, usize::MAX, ty)?;
    // `let eqSort = case unEl eqCore of Sort s -> s; _ -> __IMPOSSIBLE__`.
    let Term::Sort(s) = tc.st.terms.view(core.term) else {
        return crate::monad::base::impossible();
    };
    Ok((eq, tel, s))
}

/// `1 + size eqTel`: the arity of `primEraseEquality` under the current
/// `BUILTIN EQUALITY`.
pub fn arity(tc: &mut Tc<'_>) -> TCM<u32> {
    let (_, tel, _) = eq_telescope(tc)?;
    Ok(1 + tel.len() as u32)
}

/// `getRefl`: `BUILTIN REFL` as a function of its principal argument.
///
/// ```haskell
/// getRefl = do
///   con@(Con rf ci []) <- primRefl
///   minfo <- fmap (setOrigin Inserted) <$> getReflArgInfo rf
///   pure $ case minfo of
///     Just ai -> Con rf ci . (:[]) . Apply . setArgInfo ai
///     Nothing -> const con
/// ```
///
/// `getReflArgInfo` is "the first domain after the constructor's
/// parameters", as `rules::def::get_refl_pattern` reads it too.
pub fn refl_of(tc: &mut Tc<'_>, u: TermId) -> TCM<TermId> {
    let refl = crate::monad::builtin::get_builtin_(
        &*tc.st,
        agda_syntax::builtin::BuiltinId::BuiltinRefl,
    )?;
    let Term::Con(ch, _, _) = tc.st.terms.view(refl) else {
        return crate::monad::base::impossible();
    };
    if !tc.st.terms.spine(refl).is_empty() {
        return crate::monad::base::impossible();
    }
    let q = tc.st.terms.con_head(ch).name;
    let Some(def) = tc.st.def_id(q).and_then(|d| tc.st.definition(d)) else {
        return crate::monad::base::impossible();
    };
    let crate::monad::state::Defn::Constructor(cd) = &def.the_def else {
        return crate::monad::base::impossible();
    };
    let npars = cd.n_pars as usize;
    let ty = def.ty.get();
    let (tel, _) = crate::telescope::tele_view(&mut tc.st.terms, ty);
    match tel.entries.get(npars) {
        // `const con`.
        None => Ok(refl),
        // `Con rf ci [Apply (setArgInfo ai u)]`.
        Some(e) => {
            let mut info = tc.st.terms.arg_info(tc.st.terms.dom(e.dom).info).clone();
            info.origin = agda_syntax::common::Origin::Inserted;
            let ai = tc.st.terms.intern_arg_info(info);
            Ok(crate::substitute::apply_elims(
                &mut tc.st.terms,
                Tier::Scratch,
                refl,
                &[Elim::Apply(ai, u)],
            ))
        }
    }
}

/// `primEraseEquality`'s `PrimImpl`: the warnings, the type, and the arity.
pub fn prim_erase_equality(tc: &mut Tc<'_>) -> TCM<PrimitiveImpl> {
    // `whenM withoutKOption $ ifM (getSafeMode <$> commandLineOptions) …`.
    // `SafeFlagWithoutKFlagPrimEraseEquality` is an `errorWarnings` member,
    // which `agda-cli`'s `crate::warnings` makes fatal by name.
    let opts = tc.st.pragma_options();
    if opts.without_k_option() {
        let (name, message) = if opts.safe {
            (
                "SafeFlagWithoutKFlagPrimEraseEquality",
                "Cannot use primEraseEquality with safe and without-K flags.",
            )
        } else {
            (
                "WithoutKFlagPrimEraseEquality",
                "Using primEraseEquality with the without-K flag is inconsistent.",
            )
        };
        let range = tc.env.cold.range;
        tc.st.warn(crate::monad::state::TCWarning {
            deferred: false,
            terms: crate::monad::state::PrintedTerms::No,
            context: None,
            name,
            range,
            message: message.into(),
        });
        // Upstream's `warning`: recorded, and checking goes on.  The fatal
        // one rejects the module at its end
        // (`crate::monad::state::NON_FATAL_ERROR_WARNINGS`), printed with the
        // range and the `CheckPrimitive` frame `rules::decl::check_primitive`
        // gives it.
    }

    let (eq, tel, eq_sort) = eq_telescope(tc)?;
    // `xeqy = El eqSort $ Def eq $ map Apply $ teleArgs eqTel`.
    let args = crate::telescope::tele_args(&mut tc.st.terms, Tier::Scratch, &tel);
    let xeqy_term = tc.st.terms.def(Tier::Scratch, eq, &args);
    let xeqy = Type { sort: eq_sort, term: xeqy_term };
    let body = {
        let mut b = super::build::Build::new(tc);
        b.arrow(xeqy, xeqy)
    };
    // `telePi_ (fmap hide eqTel)`.
    let mut hidden = tel.clone();
    for e in hidden.entries.iter_mut() {
        let d: Dom = *tc.st.terms.dom(e.dom);
        let mut info = tc.st.terms.arg_info(d.info).clone();
        info.hiding = agda_syntax::common::Hiding::Hidden;
        let info = tc.st.terms.intern_arg_info(info);
        e.dom = tc.st.terms.alloc_dom(Tier::Scratch, Dom { info, ..d });
    }
    let t = crate::telescope::tele_pi(&mut tc.st.terms, Tier::Scratch, &hidden, body);

    // `refl <- getRefl`, for its failure only: the implementation rebuilds it.
    crate::monad::builtin::get_builtin_(&*tc.st, agda_syntax::builtin::BuiltinId::BuiltinRefl)?;

    Ok(PrimitiveImpl {
        ty: Some(t),
        arity: 1 + tel.len() as u32,
        arg_occurrences: Vec::new(),
    })
}

/// `normalise'` from inside the primitive, growing the stack on demand as
/// the Kan operations do (`kan::kan_whnf`).
pub fn nested_normalise(tc: &mut Tc<'_>, t: TermId) -> TCM<TermId> {
    agda_utils::stack::ensure_sufficient_stack(|| crate::reduce::normalise(tc, t))
}
