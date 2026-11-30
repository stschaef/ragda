//! The seven `*Injective` primitives, all built by `mkPrimInjective`
//! (`TypeChecking/Primitive.hs:452`):
//!
//! ```haskell
//! mkPrimInjective a b qn = do
//!   eqName <- primEqualityName
//!   let lvl0     = ClosedLevel 0
//!   let eq a t u = El (Type lvl0) <$> pure (Def eqName []) <#> pure (Level lvl0)
//!                                 <#> pure (unEl a) <@> t <@> u
//!   let f    = pure (Def qn [])
//!   ty <- nPi "t" (pure a) $ nPi "u" (pure a) $
//!               (eq b (f <@> varM 1) (f <@> varM 0))
//!           --> (eq a (      varM 1) (      varM 0))
//!   refl <- getRefl
//!   return $ PrimImpl ty $ primFun __IMPOSSIBLE__ 3 $ \ ts -> do
//!     let t  = headWithDefault __IMPOSSIBLE__ ts
//!     let eq = unArg $ fromMaybe __IMPOSSIBLE__ $ lastMaybe ts
//!     reduce' eq >>= \case
//!       Con{} -> redReturn $ refl t
//!       _     -> return $ NoReduction $ map notReduced ts
//! ```
//!
//! and the rows (`Primitive.hs:484-531`) differ only in `a`, `b` and the
//! primitive `qn` whose injectivity they state.  The reduction is `reduce`'s
//! `step_prim` arm; this module is the table entry.
//!
//! # The soundness content
//!
//! The primitive is a postulate as far as the type checker is concerned:
//! nothing inspects `f`.  It computes only when its proof argument is a
//! constructor (`refl`, the only one of `_≡_`), and then `f t ≡ f u` held by
//! `refl`, so `t` and `u` are definitionally equal and `refl t : t ≡ u` is
//! well typed on its own merits.
//!
//! # Deviation
//!
//! `getRefl` runs at reduction time (`erase::refl_of`), as for
//! `primEraseEquality`; it is also run once here, so a missing `BUILTIN REFL`
//! fails the declaration where upstream's does.

use agda_syntax::builtin::{BuiltinId, PrimitiveId};

use crate::monad::base::{Tc, TCM};
use crate::monad::builtin::{get_builtin_, get_primitive_};
use crate::syntax_internal::{Tier, Type};

use super::build::Build;
use super::scalar::{t_builtin, t_list, t_maybe, t_pair};
use super::PrimitiveImpl;

/// The `a` and `b` of a row, as upstream's `primType (undefined :: …)`.
#[derive(Clone, Copy)]
enum Ty {
    Meta,
    Char,
    Nat,
    String,
    CharList,
    Word64,
    Float,
    MaybeWord64,
    QName,
    Word64Pair,
}

/// `(a, b, the primitive whose injectivity the row states)`.
fn row(p: PrimitiveId) -> Option<(Ty, Ty, PrimitiveId)> {
    use PrimitiveId as P;
    Some(match p {
        // `primMetaToNatInjective`, `Primitive.hs:484`.
        P::PrimMetaToNatInjective => (Ty::Meta, Ty::Nat, P::PrimMetaToNat),
        // `primCharToNatInjective`, `Primitive.hs:491`.
        P::PrimCharToNatInjective => (Ty::Char, Ty::Nat, P::PrimCharToNat),
        // `primStringToListInjective`, `Primitive.hs:498`.
        P::PrimStringToListInjective => (Ty::String, Ty::CharList, P::PrimStringToList),
        // `primStringFromListInjective`, `Primitive.hs:505`.
        P::PrimStringFromListInjective => (Ty::CharList, Ty::String, P::PrimStringFromList),
        // `primWord64ToNatInjective`, `Primitive.hs:512`.
        P::PrimWord64ToNatInjective => (Ty::Word64, Ty::Nat, P::PrimWord64ToNat),
        // `primFloatToWord64Injective`, `Primitive.hs:519`.
        P::PrimFloatToWord64Injective => (Ty::Float, Ty::MaybeWord64, P::PrimFloatToWord64),
        // `primQNameToWord64sInjective`, `Primitive.hs:526`.
        P::PrimQNameToWord64sInjective => (Ty::QName, Ty::Word64Pair, P::PrimQNameToWord64s),
        _ => return None,
    })
}

/// Is `p` one of the `mkPrimInjective` rows?
#[must_use]
pub fn is_row(p: PrimitiveId) -> bool {
    row(p).is_some()
}

/// Every row takes `t`, `u` and the equation.
pub const ARITY: u32 = 3;

fn prim_type(b: &mut Build<'_, '_>, t: Ty) -> TCM<Type> {
    match t {
        Ty::Meta => t_builtin(b, BuiltinId::BuiltinAgdaMeta),
        Ty::Char => t_builtin(b, BuiltinId::BuiltinChar),
        Ty::Nat => t_builtin(b, BuiltinId::BuiltinNat),
        Ty::String => t_builtin(b, BuiltinId::BuiltinString),
        Ty::Word64 => t_builtin(b, BuiltinId::BuiltinWord64),
        Ty::Float => t_builtin(b, BuiltinId::BuiltinFloat),
        Ty::QName => t_builtin(b, BuiltinId::BuiltinQName),
        Ty::CharList => {
            let c = get_builtin_(b.tc.st, BuiltinId::BuiltinChar)?;
            t_list(b, c)
        }
        Ty::MaybeWord64 => {
            let w = get_builtin_(b.tc.st, BuiltinId::BuiltinWord64)?;
            t_maybe(b, w)
        }
        Ty::Word64Pair => {
            let w = get_builtin_(b.tc.st, BuiltinId::BuiltinWord64)?;
            let pair = t_pair(b, w, w)?;
            let s = b.set_at(0);
            Ok(b.el_sort(s, pair))
        }
    }
}

/// `eq a t u = El (Type lvl0) $ Def eqName [] <#> Level lvl0 <#> unEl a <@> t <@> u`.
fn eq(
    b: &mut Build<'_, '_>,
    eq_name: crate::syntax_internal::QNameId,
    a: Type,
    t: crate::syntax_internal::TermId,
    u: crate::syntax_internal::TermId,
) -> Type {
    let l0 = b.tc.st.terms.closed_level(Tier::Scratch, 0);
    let lvl0 = b.tc.st.terms.level_term(Tier::Scratch, l0);
    let head = b.tc.st.terms.def(Tier::Scratch, eq_name, &[]);
    let e = b.happ(head, lvl0);
    let e = b.happ(e, a.term);
    let e = b.app(e, t);
    let e = b.app(e, u);
    let s = b.set_at(0);
    b.el_sort(s, e)
}

/// `mkPrimInjective a b qn`'s `PrimImpl`, for row `p`; `None` if `p` is not
/// a row.
pub fn impl_for(tc: &mut Tc<'_>, p: PrimitiveId) -> TCM<Option<PrimitiveImpl>> {
    let Some((ta, tb, fp)) = row(p) else {
        return Ok(None);
    };
    let eq_name = crate::monad::builtin::prim_equality_name(tc)?;
    // `getPrimitive`: the row's function must have been declared already.
    let f_name = get_primitive_(tc.st, fp)?.name;
    let mut b = Build::new(tc);
    let a = prim_type(&mut b, ta)?;
    let bty = prim_type(&mut b, tb)?;
    let ty = b.npi("t", a, |b, t| {
        b.npi("u", a, |b, u| {
            let vt = b.var(t);
            let vu = b.var(u);
            let f = b.tc.st.terms.def(Tier::Scratch, f_name, &[]);
            let ft = b.app(f, vt);
            let fu = b.app(f, vu);
            let lhs = eq(b, eq_name, bty, ft, fu);
            let vt = b.var(t);
            let vu = b.var(u);
            let rhs = eq(b, eq_name, a, vt, vu);
            Ok(b.arrow(lhs, rhs))
        })
    })?;
    // `refl <- getRefl`, for its failure only; see the module's deviation.
    get_builtin_(&*tc.st, BuiltinId::BuiltinRefl)?;
    Ok(Some(PrimitiveImpl { ty: Some(ty), arity: ARITY, arg_occurrences: Vec::new() }))
}
