-- Agda.Builtin.FromNat with a Constraint that fails for the literal:
-- `Constraint 0` is ⊥, so `0 : Pos` has no instance argument.
module RejLibraryConstraint where
open import Agda.Builtin.Nat
open import Agda.Builtin.FromNat

record ⊤ : Set where
  constructor tt

data ⊥ : Set where

NonZero : Nat → Set
NonZero zero    = ⊥
NonZero (suc _) = ⊤

data Pos : Set where
  pos : Nat → Pos

instance
  top : ⊤
  top = tt

  NumberPos : Number Pos
  NumberPos = record { Constraint = NonZero ; fromNat = λ n → pos n }

one : Pos
one = 1

zero′ : Pos
zero′ = 0
