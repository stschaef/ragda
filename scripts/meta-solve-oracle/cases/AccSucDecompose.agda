-- `reduceNat` (Reduce.hs:651) drops the argument's blocker: `suc (_m x)` is
-- in whnf and not blocked, so `suc (_m x) = suc (suc x)` decomposes and
-- solves `_m`.  The `verify` row pins the solution.
module AccSucDecompose where

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

mutual
  M : Nat → Nat
  M = _

  test : (x : Nat) → suc (M x) ≡ suc (suc x)
  test x = refl

verify : (x : Nat) → M x ≡ suc x
verify x = refl
