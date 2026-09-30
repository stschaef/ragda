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

/* -------------------------------------------------------------------------- */
/* Kan operations: the data, and the system builder                           */
/* -------------------------------------------------------------------------- */

/// `Command`: which of the two Kan operations `primTransHComp` is running.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Command {
    DoTransp,
    DoHComp,
}

/// `KanOperation`: the data of a `transp` or an `hcomp` problem.
///
/// ```haskell
/// data KanOperation
///   = TranspOp { kanOpCofib :: Blocked (Arg Term), kanOpBase :: Arg Term }
///   | HCompOp  { kanOpCofib :: Blocked (Arg Term), kanOpSides :: Arg Term
///              , kanOpBase  :: Arg Term }
/// ```
///
/// # Deviation from the Haskell original
///
/// The cofibration's `Blocked` wrapper and the `Arg`s are dropped: every
/// reader of a `KanOperation` in the ported builders (`doPiKanOp`,
/// `doPathPKanOp`) uses `unArg . ignoreBlocking` of the cofibration and
/// `unArg` of the rest, and the blocking information is kept by the caller in
/// [`crate::reduce`], which is where a stuck result is assembled.
#[derive(Clone, Copy, Debug)]
pub enum KanOperation {
    TranspOp {
        /// `kanOpCofib`: where the transport is the identity.
        cofib: TermId,
        /// `kanOpBase`: the element of the fibre over `i0`.
        base: TermId,
    },
    HCompOp {
        /// `kanOpCofib`: the extent of the partial element.
        cofib: TermId,
        /// `kanOpSides`: the partial element.
        sides: TermId,
        /// `kanOpBase`.
        base: TermId,
    },
}

impl KanOperation {
    /// `kanOpCofib`, with the blocking ignored.
    #[must_use]
    pub fn cofib(self) -> TermId {
        match self {
            KanOperation::TranspOp { cofib, .. } | KanOperation::HCompOp { cofib, .. } => cofib,
        }
    }
    /// `kanOpBase`.
    #[must_use]
    pub fn base(self) -> TermId {
        match self {
            KanOperation::TranspOp { base, .. } | KanOperation::HCompOp { base, .. } => base,
        }
    }
    /// `kanOpName`, for messages.
    #[must_use]
    pub fn name(self) -> &'static str {
        match self {
            KanOperation::TranspOp { .. } => "primTransp",
            KanOperation::HCompOp { .. } => "primHComp",
        }
    }
}

/// `combineSys' l ty xs`: build a partial element out of a list of
/// `(ψ, PartialP ψ (λ o → ty))` faces, and compute its extent.
///
/// ```haskell
/// combine [] = (iz,) <$> (pure tEmpty <#> l <#> ilam "o" (\ _ -> ty))
/// combine [(psi, u)] = (,) <$> psi <*> u
/// combine ((psi, u):xs) = do
///   (phi, c) <- combine xs
///   (,) <$> imax psi (pure phi) <*> pOr l ty psi (pure phi) u (pure c)
/// pOr l ty phi psi u0 u1 = pure tPOr <#> l <@> phi <@> psi <#> ilam "o" (\ _ -> ty)
///                            <@> u0 <@> u1
/// ```
///
/// Every term passed in must be valid at the builder's current depth, and so
/// is the result.  The fold runs right to left over the slice, as upstream's
/// recursion does, but as a loop.
pub fn combine_sys_prime(
    b: &mut crate::primitive::build::Build<'_, '_>,
    l: TermId,
    ty: TermId,
    xs: &[(TermId, TermId)],
) -> TCM<(TermId, TermId)> {
    use agda_syntax::builtin::PrimitiveId;
    let Some((&(last_psi, last_u), init)) = xs.split_last() else {
        let empty = get_builtin_(b.tc.st, BuiltinId::BuiltinIsOneEmpty)?;
        let iz = prim_izero(b.tc)?;
        let ty_o = b.open(ty);
        let fam = b.ilam("o", |b, _| Ok(b.get(ty_o)))?;
        let t = b.happ(empty, l);
        let t = b.happ(t, fam);
        return Ok((iz, t));
    };
    let por = crate::monad::builtin::get_term_(b.tc, "combineSys", PrimitiveId::PrimPOr)?;
    let (mut phi, mut c) = (last_psi, last_u);
    for &(psi, u) in init.iter().rev() {
        let ty_o = b.open(ty);
        let fam = b.ilam("o", |b, _| Ok(b.get(ty_o)))?;
        let t = b.happ(por, l);
        let t = b.app(t, psi);
        let t = b.app(t, phi);
        let t = b.happ(t, fam);
        let t = b.app(t, u);
        c = b.app(t, c);
        phi = imax(b.tc, psi, phi)?;
    }
    Ok((phi, c))
}

/// `combineSys l ty xs = snd <$> combineSys' l ty xs`.
pub fn combine_sys(
    b: &mut crate::primitive::build::Build<'_, '_>,
    l: TermId,
    ty: TermId,
    xs: &[(TermId, TermId)],
) -> TCM<TermId> {
    Ok(combine_sys_prime(b, l, ty, xs)?.1)
}

/// `decomposeInterval`: [`crate::conversion::cubical::decompose_interval`]
/// with the inconsistent conjuncts (a variable forced to both endpoints)
/// discarded and each surviving constraint set flattened to `var ↦ Bool`.
pub fn decompose_interval_consistent(
    tc: &mut Tc<'_>,
    t: TermId,
) -> TCM<Vec<(std::collections::BTreeMap<u32, bool>, Vec<TermId>)>> {
    let raw = crate::conversion::cubical::decompose_interval(tc, t)?;
    Ok(raw
        .into_iter()
        .filter_map(|(bsm, ts)| {
            let bm: Option<std::collections::BTreeMap<u32, bool>> = bsm
                .into_iter()
                .map(|(k, v)| v.to_singleton().map(|b| (k, b)))
                .collect();
            bm.map(|bm| (bm, ts))
        })
        .collect())
}
