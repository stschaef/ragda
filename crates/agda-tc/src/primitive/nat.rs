//! The natural-number rows of `primitiveFunctions`
//! (`TypeChecking/Primitive.hs:886-897`):
//!
//! ```haskell
//! , PrimNatPlus      |-> mkPrimFun2 ((+)                     :: Op Nat)
//! , PrimNatMinus     |-> mkPrimFun2 ((\x y -> max 0 (x - y)) :: Op Nat)
//! , PrimNatTimes     |-> mkPrimFun2 ((*)                     :: Op Nat)
//! , PrimNatDivSucAux |-> mkPrimFun4 ((\k m n j -> k + div (max 0 $ n + m - j) (m + 1)) :: Nat -> Nat -> Op Nat)
//! , PrimNatModSucAux |->
//!     let aux :: Nat -> Nat -> Op Nat
//!         aux k m n j | n > j     = mod (n - j - 1) (m + 1)
//!                     | otherwise = k + n
//!     in mkPrimFun4 aux
//! , PrimNatEquality  |-> mkPrimFun2 ((==) :: Rel Nat)
//! , PrimNatLess      |-> mkPrimFun2 ((<)  :: Rel Nat)
//! ```
//!
//! # Where they come from
//!
//! None of these is declared with `primitive`: `checkPrimitive` refuses them
//! ([`super::is_builtin_not_primitive`]).  They are reached through
//! `{-# BUILTIN NATPLUS _+_ #-}` and its siblings, whose `BuiltinPrim` arm
//! (`Rules/Builtin.hs:805`) turns the user's `_+_` into a
//! `Primitive { primClauses = cls }` *keeping its clauses*, after
//! `verifyPlus` and friends have checked that those clauses agree with the
//! primitive.  The type half is `rules::builtin`'s `t_nat2`/`t_nat4`/
//! `t_nat_rel`; this file is only the bodies.
//!
//! # How they reduce
//!
//! `reducePrimitive` (`TypeChecking/Reduce.hs:779`): the implementation runs
//! first; `mkPrimFunN`'s `redBind (toA v)` reduces each argument in turn and
//! `FromTerm Nat` (`fromLiteral`) accepts only a `Lit (LitNat n)` -- a `suc`
//! tower over a literal is one already, by `reduceNat`.  The first argument
//! that is not a literal makes it `NoReduction`, and since `cls` is non-empty
//! the definition then reduces by its clauses, with the arguments already
//! reduced (`reduceNormalE v0 f es1'`).  `reduce::Machine::step_prim_nat` is
//! that state machine.
//!
//! # Every row here is trusted arithmetic
//!
//! As in [`super::scalar`]: an answer here is a number the conversion checker
//! believes.  `Nat` is Haskell's arbitrary-precision `Integer` (a newtype),
//! and so is [`BigInt`]; nothing is truncated at 2^31 or 2^64.

use crate::primitive::scalar::Out;
use agda_syntax::builtin::PrimitiveId;
use num_bigint::BigInt;

/// Is `p` one of the rows this file implements?
#[must_use]
pub fn is_row(p: PrimitiveId) -> bool {
    use PrimitiveId as P;
    matches!(
        p,
        P::PrimNatPlus
            | P::PrimNatMinus
            | P::PrimNatTimes
            | P::PrimNatDivSucAux
            | P::PrimNatModSucAux
            | P::PrimNatEquality
            | P::PrimNatLess
    )
}

/// `primFunArity`: the `N` of `mkPrimFunN`.
#[must_use]
pub fn arity(p: PrimitiveId) -> u32 {
    use PrimitiveId as P;
    match p {
        P::PrimNatDivSucAux | P::PrimNatModSucAux => 4,
        _ if is_row(p) => 2,
        _ => 0,
    }
}

/// The Haskell function of row `p`, on decoded arguments.  `None` for a
/// non-row or the wrong number of arguments, which the machine never asks.
#[must_use]
pub fn apply(p: PrimitiveId, a: &[BigInt]) -> Option<Out> {
    use PrimitiveId as P;
    let zero = BigInt::from(0u32);
    Some(match (p, a) {
        (P::PrimNatPlus, [x, y]) => Out::Nat(x + y),
        // `max 0 (x - y)`: monus.
        (P::PrimNatMinus, [x, y]) => Out::Nat(std::cmp::max(zero, x - y)),
        (P::PrimNatTimes, [x, y]) => Out::Nat(x * y),
        // `k + div (max 0 $ n + m - j) (m + 1)`.  `m + 1 >= 1`, and the
        // dividend is non-negative, so Haskell's flooring `div` and Rust's
        // truncating `/` agree.
        (P::PrimNatDivSucAux, [k, m, n, j]) => {
            let num = std::cmp::max(zero, n + m - j);
            Out::Nat(k + num / (m + 1u32))
        }
        // `n > j = mod (n - j - 1) (m + 1)`, `otherwise = k + n`.  Again the
        // operands are non-negative, so `mod` and `%` agree.
        (P::PrimNatModSucAux, [k, m, n, j]) => {
            if n > j {
                Out::Nat((n - j - 1u32) % (m + 1u32))
            } else {
                Out::Nat(k + n)
            }
        }
        (P::PrimNatEquality, [x, y]) => Out::Bool(x == y),
        (P::PrimNatLess, [x, y]) => Out::Bool(x < y),
        _ => return None,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use PrimitiveId as P;

    fn n(p: PrimitiveId, a: &[i64]) -> BigInt {
        let a: Vec<BigInt> = a.iter().map(|x| BigInt::from(*x)).collect();
        match apply(p, &a) {
            Some(Out::Nat(v)) => v,
            _ => panic!("{p:?} {a:?}"),
        }
    }

    fn b(p: PrimitiveId, a: &[i64]) -> bool {
        let a: Vec<BigInt> = a.iter().map(|x| BigInt::from(*x)).collect();
        match apply(p, &a) {
            Some(Out::Bool(v)) => v,
            _ => panic!("{p:?} {a:?}"),
        }
    }

    /// `div`/`mod` as `Agda.Builtin.Nat` defines them:
    /// `div-helper 0 m n m`, `mod-helper 0 m n m`.
    #[test]
    fn the_rows_compute_upstreams_functions() {
        assert_eq!(n(P::PrimNatPlus, &[2, 3]), BigInt::from(5));
        assert_eq!(n(P::PrimNatMinus, &[5, 7]), BigInt::from(0));
        assert_eq!(n(P::PrimNatMinus, &[7, 5]), BigInt::from(2));
        assert_eq!(n(P::PrimNatTimes, &[6, 7]), BigInt::from(42));
        // 17 / 5: `div-helper 0 4 17 4`.
        assert_eq!(n(P::PrimNatDivSucAux, &[0, 4, 17, 4]), BigInt::from(3));
        assert_eq!(n(P::PrimNatModSucAux, &[0, 4, 17, 4]), BigInt::from(2));
        // Division by `suc 0`.
        assert_eq!(n(P::PrimNatDivSucAux, &[0, 0, 9, 0]), BigInt::from(9));
        assert_eq!(n(P::PrimNatModSucAux, &[0, 0, 9, 0]), BigInt::from(0));
        // The `otherwise` arm of `aux`.
        assert_eq!(n(P::PrimNatModSucAux, &[1, 4, 2, 3]), BigInt::from(3));
        assert!(b(P::PrimNatEquality, &[3, 3]));
        assert!(!b(P::PrimNatEquality, &[3, 4]));
        assert!(b(P::PrimNatLess, &[3, 4]));
        assert!(!b(P::PrimNatLess, &[4, 4]));
        // No truncation across 2^31 or 2^64.
        let big: BigInt = BigInt::from(u64::MAX) + 1u32;
        match apply(P::PrimNatPlus, &[BigInt::from(u64::MAX), BigInt::from(1)]) {
            Some(Out::Nat(v)) => assert_eq!(v, big),
            _ => panic!(),
        }
        assert!(apply(P::PrimNatPlus, &[BigInt::from(1)]).is_none());
        assert_eq!(arity(P::PrimNatDivSucAux), 4);
        assert_eq!(arity(P::PrimNatLess), 2);
        assert_eq!(arity(P::PrimShowNat), 0);
    }
}
