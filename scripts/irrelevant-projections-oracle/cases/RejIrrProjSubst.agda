{-# OPTIONS --irrelevant-projections #-}
-- Fail/Issue543 in miniature: from squash true ≡ squash false to true ≡ false.
module RejIrrProjSubst where
data _≡_ {A : Set} (x : A) : A → Set where
  refl : x ≡ x
subst : {A : Set} (P : A → Set) {x y : A} → x ≡ y → P x → P y
subst P refl px = px
data Bool : Set where
  true false : Bool
record Squash (A : Set) : Set where
  constructor squash
  field
    .unsquash : A
open Squash
sq : squash true ≡ squash false
sq = refl
.bad : true ≡ false
bad = subst (λ s → unsquash (squash true) ≡ unsquash s) sq refl
