//! `primForce` and `primForceLemma` (`TypeChecking/Primitive.hs:604-662`),
//! the two primitives `Agda/Builtin/Strict.agda` declares.
//!
//! ```haskell
//! genPrimForce b ret = do
//!   t <- hPi "a" (el primLevel) $ hPi "b" (el primLevel) $
//!        hPi "A" (varS 1) $ hPi "B" (varT 2 0 --> varS 1) b
//!   return $ PrimImpl t $ primFun __IMPOSSIBLE__ 6 $ \ ts ->
//!     case ts of
//!       [a, b, s, t, u, f] -> do
//!         u <- reduceB' u
//!         let isWHNF Blocked{} = return False
//!             isWHNF (NotBlocked _ u) = case unArg u of
//!                 Lit{} -> True; Con{} -> True; Lam{} -> True; Pi{} -> True
//!                 Sort{} -> True; Level{} -> True; DontCare{} -> True
//!                 Def q _ -> Datatype{} or Record{}
//!                 Var{} -> False
//!         ifM (isWHNF u)
//!             (redReturn $ ret (unArg f) (ignoreBlocking u))
//!             (return $ NoReduction $ map notReduced [a, b, s, t] ++ [reduced u, notReduced f])
//!
//! primForce      = genPrimForce (…) $ \ f u -> apply f [u]
//! primForceLemma = genPrimForce (…) $ \ _ _ -> refl
//! ```
//!
//! # The soundness content
//!
//! `primForce x f` reduces to `f x` only when `x` is in weak head normal
//! form and *not* neutral; `primForceLemma x f : primForce x f ≡ f x`
//! reduces to `refl` under the same condition, when the two sides are
//! convertible by that very reduction.  On a variable, a blocked term or a
//! stuck function application both stay stuck, so `primForceLemma x f` at a
//! variable `x` is not `refl` and claiming it is fails.  The reduction itself
//! lives in `crate::reduce`'s `step_prim` arm; this module is the table entry
//! and the type.

use agda_syntax::builtin::BuiltinId;

use crate::monad::base::{Tc, TCErr, TCM};
use crate::monad::builtin::get_builtin_;
use crate::primitive::build::Build;
use crate::primitive::PrimitiveImpl;
use crate::syntax_internal::{TermId, Tier, Type};

/// `hPi "a" Level $ hPi "b" Level $ hPi "A" (Set a) $ hPi "B" (A → Set b) $ body`.
/// `body` gets the de Bruijn *levels* of a, b, A, B.
fn gen_type<F>(tc: &mut Tc<'_>, body: F) -> TCM<Type>
where
    F: FnOnce(&mut Build<'_, '_>, [u32; 4]) -> TCM<Type>,
{
    let mut b = Build::new(tc);
    let lvl = super::cubical::t_level(&mut b)?;
    b.hpi("a", lvl.clone(), |b, a| {
        b.hpi("b", lvl, |b, bl| {
            // `varS 1`: `Set a`.
            let av = b.var(a);
            let s = b.tm_sort(av);
            let set_a = b.sort_as_type(s);
            b.hpi("A", set_a, |b, ta| {
                // `varT 2 0 --> varS 1`: `A → Set b`.
                let (av, tav) = (b.var(a), b.var(ta));
                let dom = b.el_at(av, tav);
                let bv = b.var(bl);
                let s = b.tm_sort(bv);
                let set_b = b.sort_as_type(s);
                let bty = b.arrow(dom, set_b);
                b.hpi("B", bty, |b, tb| body(b, [a, bl, ta, tb]))
            })
        })
    })
}

/// `(x : A) → ((y : A) → B y)`, then `k x f` for the result type.
fn x_and_f<F>(b: &mut Build<'_, '_>, v: [u32; 4], k: F) -> TCM<Type>
where
    F: FnOnce(&mut Build<'_, '_>, u32, u32) -> TCM<Type>,
{
    let [a, bl, ta, tb] = v;
    let (av, tav) = (b.var(a), b.var(ta));
    let x_ty = b.el_at(av, tav);
    b.npi("x", x_ty, |b, x| {
        let (av, tav) = (b.var(a), b.var(ta));
        let y_ty = b.el_at(av, tav);
        let f_ty = b.npi("y", y_ty, |b, y| {
            let (bv, tbv, yv) = (b.var(bl), b.var(tb), b.var(y));
            let by = b.app(tbv, yv);
            Ok(b.el_at(bv, by))
        })?;
        b.npi("f", f_ty, |b, f| k(b, x, f))
    })
}

/// `primForce : ∀ {a b} {A : Set a} {B : A → Set b} (x : A) → (∀ y → B y) → B x`.
pub fn prim_force(tc: &mut Tc<'_>) -> TCM<PrimitiveImpl> {
    let t = gen_type(tc, |b, v| {
        let [_, bl, _, tb] = v;
        x_and_f(b, v, |b, x, _f| {
            let (bv, tbv, xv) = (b.var(bl), b.var(tb), b.var(x));
            let bx = b.app(tbv, xv);
            Ok(b.el_at(bv, bx))
        })
    })?;
    Ok(super::cubical::impl_of(t, 6, Vec::new()))
}

/// `primForceLemma : ∀ {a b} {A : Set a} {B : A → Set b} (x : A) (f : ∀ y → B y)
///                   → primForce x f ≡ f x`.
///
/// `getRefl` is read here once so that a missing `BUILTIN REFL` is raised at
/// the declaration, where upstream's `primRefl` raises it.
pub fn prim_force_lemma(tc: &mut Tc<'_>) -> TCM<PrimitiveImpl> {
    get_builtin_(&*tc.st, BuiltinId::BuiltinRefl)?;
    let eq = get_builtin_(&*tc.st, BuiltinId::BuiltinEquality)?;
    let force = crate::monad::builtin::get_primitive_name(
        &*tc.st,
        agda_syntax::builtin::PrimitiveId::PrimForce,
    )
    .ok_or(TCErr::NotImplemented(
        "primForceLemma declared before primForce (upstream: getPrimitive PrimForce)",
    ))?;
    let t = gen_type(tc, |b, v| {
        let [a, bl, ta, tb] = v;
        x_and_f(b, v, |b, x, f| {
            // `primEquality <#> b <#> (B x) <@> (primForce <#> a <#> b <#> A <#> B <@> x <@> f) <@> (f x)`
            let (bv, tbv, xv) = (b.var(bl), b.var(tb), b.var(x));
            let bx = b.app(tbv, xv);
            let lhs = {
                let d = b.tc.st.terms.def(Tier::Scratch, force, &[]);
                let (av, bv, tav, tbv, xv, fv) =
                    (b.var(a), b.var(bl), b.var(ta), b.var(tb), b.var(x), b.var(f));
                let d = b.happ(d, av);
                let d = b.happ(d, bv);
                let d = b.happ(d, tav);
                let d = b.happ(d, tbv);
                let d = b.app(d, xv);
                b.app(d, fv)
            };
            let (fv, xv) = (b.var(f), b.var(x));
            let rhs = b.app(fv, xv);
            let e = b.happ(eq, bv);
            let e = b.happ(e, bx);
            let e = b.app(e, lhs);
            let e = b.app(e, rhs);
            let bv = b.var(bl);
            Ok(b.el_at(bv, e))
        })
    })?;
    Ok(super::cubical::impl_of(t, 6, Vec::new()))
}

/// The `refl` that `primForceLemma` returns: `primRefl`, the bare
/// `BUILTIN REFL` constructor.
pub fn refl(tc: &mut Tc<'_>) -> TCM<TermId> {
    get_builtin_(&*tc.st, BuiltinId::BuiltinRefl)
}
