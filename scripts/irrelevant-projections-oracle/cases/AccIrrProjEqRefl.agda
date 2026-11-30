{-# OPTIONS --irrelevant-projections #-}
-- Squashed values are all equal; an irrelevant projection in an irrelevant
-- argument position re-squashes.
module AccIrrProjEqRefl where
data _≡_ {A : Set} (x : A) : A → Set where
  refl : x ≡ x
data Bool : Set where
  true false : Bool
record Squash (A : Set) : Set where
  constructor squash
  field
    .unsquash : A
open Squash
sq : squash true ≡ squash false
sq = refl
resq : {A : Set} → Squash A → Squash A
resq s = squash (unsquash s)
e : (s : Squash Bool) → resq s ≡ s
e s = refl
