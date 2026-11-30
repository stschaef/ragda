-- `useInjectivity` (Injectivity.hs): `isZero` is constructor-headed, so
-- `isZero X = true` has exactly one candidate clause and solves X := zero.
-- `verify` pins the solution.
module AccInvertUnique where

open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

isZero : Nat → Bool
isZero zero    = true
isZero (suc n) = false

mutual
  X : Nat
  X = _

  test : isZero X ≡ true
  test = refl

verify : X ≡ zero
verify = refl
