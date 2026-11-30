//! `primRewriteNoMatch` (`TypeChecking/Primitive.hs:689`), the one primitive
//! `Agda/Builtin/Equality/Rewrite.agda` declares.
//!
//! ```haskell
//! primRewriteNoMatch = do
//!   t <- hPi "a" (el primLevel) $
//!        hPi "A" (pure $ sort $ varSort 0) $
//!        (el (pure $ var 0) --> el (pure $ var 0))
//!   return $ PrimImpl t $ primFun __IMPOSSIBLE__ 3 $ \ ~[l, a, x] -> do
//!     allowed <- viewTC eAllowedReductions
//!     if RewriteNoMatchReductions `SmallSet.member` allowed
//!     then redReturn $ unArg x
//!     else return $ NoReduction $ notReduced <$> [l, a, x]
//! ```
//!
//! It is the identity everywhere except while `NonLinPattern.hs:131` turns a
//! rewrite rule's left-hand side into a pattern, which deletes
//! `RewriteNoMatchReductions` so that the wrapped subterm becomes a `PTerm`.
//! The reduction is `crate::reduce`'s `PrimRewriteNoMatch` arm.
//!
//! # Deviation from the Haskell original
//!
//! Upstream's `el` gives both `A`-typed domains the sort `Set₀`
//! (`Primitive/Base.hs`'s `el = El (mkType 0)`), which is a placeholder its
//! conversion never inspects for these terms.  Here they get their real sort,
//! `Set a`, as [`super::cubical`]'s signatures do; the type's *term* is the
//! same, and that is what `checkPrimitive` compares.

use crate::monad::base::{Tc, TCM};
use crate::primitive::build::Build;
use crate::primitive::PrimitiveImpl;

/// The type `{a : Level} {A : Set a} → A → A`, arity 3.
pub fn prim_rewrite_no_match(tc: &mut Tc<'_>) -> TCM<PrimitiveImpl> {
    let mut b = Build::new(tc);
    let lvl = super::cubical::t_level(&mut b)?;
    let t = b.hpi("a", lvl, |b, a| {
        let av = b.var(a);
        let s = b.tm_sort(av);
        let set_a = b.tc.st.terms.sort_term(crate::syntax_internal::Tier::Scratch, s);
        let ls = super::cubical::lsuc(b, av)?;
        let dom = b.el_at(ls, set_a);
        b.hpi("A", dom, |b, ba| {
            let (av, bav) = (b.var(a), b.var(ba));
            let x = b.el_at(av, bav);
            let (av, bav) = (b.var(a), b.var(ba));
            let y = b.el_at(av, bav);
            Ok(b.arrow(x, y))
        })
    })?;
    Ok(super::cubical::impl_of(t, 3, Vec::new()))
}
