//! `Agda.TypeChecking.Primitive.Cubical.Base`: `requireCubical`, the interval
//! type, and the `imax`/`imin`/`ineg` smart constructors.
//!
//! The interval *view* (`intervalView'`/`intervalUnview'`) already lives in
//! [`crate::conversion::cubical`], where the conversion checker needed it
//! first; this module re-exports it rather than duplicating it, so there is
//! exactly one place that decides what an interval expression is.

use crate::monad::base::{Tc, TCErr, TCM};
use crate::monad::builtin::{get_builtin, get_builtin_};
use crate::syntax_internal::{NodeTag, TermId, Tier, Type};
use agda_syntax::builtin::BuiltinId;
use agda_syntax::common::Cubical;

pub use crate::conversion::cubical::{interval_unview, interval_view, IntervalView};

/// `requireCubical`:
///
/// ```haskell
/// requireCubical' wanted reason = do
///   cubical         <- cubicalOption
///   inErasedContext <- hasQuantity0 <$> viewTC eQuantityZeroHardCompile
///   case cubical of
///     Just CFull -> return ()
///     Just CErased | wanted /= CFull || inErasedContext -> return ()
///     Just CWithoutGlue | wanted == CWithoutGlue -> return ()
///     _ -> typeError $ NeedOptionCubical wanted reason
/// ```
///
/// # Deviation from the Haskell original
///
/// `eQuantityZeroHardCompile` is an erasure-modality environment field, and
/// erasure is a `DialectPolicy` switch that Mikan deletes.  Reading it would
/// make `--erased-cubical` accept in an erased context; **not** reading it makes
/// `--erased-cubical` reject where upstream accepts, which is an over-rejection
/// and never an over-acceptance.  That is the side to err on, so the erased
/// context is treated as absent and the case is noted here rather than guessed.
pub fn require_cubical(tc: &Tc<'_>, wanted: Cubical) -> TCM<()> {
    let cubical = tc.st.pragma_options().cubical;
    match cubical {
        Some(Cubical::CFull) => Ok(()),
        // `Just CErased | wanted /= CFull || inErasedContext`.  With
        // `inErasedContext` unavailable (see the deviation note) this is the
        // `wanted /= CFull` half only.
        Some(Cubical::CErased) if wanted != Cubical::CFull => Ok(()),
        Some(Cubical::CWithoutGlue) if wanted == Cubical::CWithoutGlue => Ok(()),
        _ => Err(need_option_cubical(wanted)),
    }
}

/// `NeedOptionCubical wanted reason`.
fn need_option_cubical(wanted: Cubical) -> TCErr {
    let flag = agda_syntax::common::cubical_option_string(wanted);
    crate::primitive::type_error(
        "NeedOptionCubical",
        format!("Option {flag} needed"),
    )
}

/// `primIntervalType = El intervalSort <$> primInterval`, where
/// `intervalSort = IntervalUniv`.
pub fn prim_interval_type(tc: &mut Tc<'_>) -> TCM<Type> {
    let term = get_builtin_(tc.st, BuiltinId::BuiltinInterval)?;
    let sort = tc.st.terms.nullary_sort(Tier::Scratch, NodeTag::IntervalUniv);
    Ok(Type { sort, term })
}

/// `primIntervalType`, but `None` rather than an error when `BUILTIN INTERVAL`
/// is unbound — for the callers that have a fallback.
pub fn prim_interval_type_opt(tc: &mut Tc<'_>) -> Option<Type> {
    let term = get_builtin(tc.st, BuiltinId::BuiltinInterval)?;
    let sort = tc.st.terms.nullary_sort(Tier::Scratch, NodeTag::IntervalUniv);
    Some(Type { sort, term })
}

/// `primIZero` as a term.
pub fn prim_izero(tc: &mut Tc<'_>) -> TCM<TermId> {
    get_builtin_(tc.st, BuiltinId::BuiltinIZero)
}

/// `primIOne` as a term.
pub fn prim_ione(tc: &mut Tc<'_>) -> TCM<TermId> {
    get_builtin_(tc.st, BuiltinId::BuiltinIOne)
}

/// `primIsOne` as a term.
pub fn prim_is_one(tc: &mut Tc<'_>) -> TCM<TermId> {
    get_builtin_(tc.st, BuiltinId::BuiltinIsOne)
}

/// `imax x y = intervalUnview (IMax (argN x) (argN y))`.
pub fn imax(tc: &mut Tc<'_>, x: TermId, y: TermId) -> TCM<TermId> {
    interval_unview(tc, IntervalView::IMax(x, y))
        .ok_or(TCErr::NotImplemented("primIMax is not bound"))
}

/// `imin x y = intervalUnview (IMin (argN x) (argN y))`.
pub fn imin(tc: &mut Tc<'_>, x: TermId, y: TermId) -> TCM<TermId> {
    interval_unview(tc, IntervalView::IMin(x, y))
        .ok_or(TCErr::NotImplemented("primIMin is not bound"))
}

/// `ineg x = intervalUnview (INeg (argN x))`.
pub fn ineg(tc: &mut Tc<'_>, x: TermId) -> TCM<TermId> {
    interval_unview(tc, IntervalView::INeg(x))
        .ok_or(TCErr::NotImplemented("primINeg is not bound"))
}
