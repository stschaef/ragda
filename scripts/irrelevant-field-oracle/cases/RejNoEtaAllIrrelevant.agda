-- A no-eta-equality record with only irrelevant fields is not
-- irrelevant (#2607): two of its values are not definitionally equal.
-- The eta twin is AccEtaAllIrrelevant.
module RejNoEtaAllIrrelevant where

data _≡_ {A : Set} (a : A) : A → Set where
  refl : a ≡ a

data Bool : Set where
  true false : Bool

record U : Set where
  no-eta-equality
  field .u : Bool

bad : (a b : U) → a ≡ b
bad a b = refl
