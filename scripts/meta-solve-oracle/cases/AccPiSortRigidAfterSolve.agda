-- Twin of RejPiSortRigidAfterSolve at the right sort.
module AccPiSortRigidAfterSolve where

open import Agda.Primitive

postulate
  F : ∀ {a} → Set a → Set a

T : Setω
T = (l : Level) → F {_} (Set l)
