-- Agda.Builtin.FromNat with a Constraint that holds for the literal:
-- `Constraint 1` reduces to ⊤, found by instance search; pinned by refl.
module AccLibraryConstraint where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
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

thm : one ≡ pos (suc zero)
thm = refl
