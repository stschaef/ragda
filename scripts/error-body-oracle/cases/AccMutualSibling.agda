-- The twin of RejMutualSibling: the later member picks the solution that
-- discharges the constraint.
module AccMutualSibling where

open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

g : Bool → Nat
g false = 1
g true  = 0

mutual
  b : Nat → Bool
  b = _

  c : g (b 0) ≡ 0
  c = refl

  solve : b ≡ λ _ → true
  solve = refl
