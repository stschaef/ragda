-- Eta twin of RejNoEtaAllIrrelevant: with eta, any two values of a record
-- whose fields are all irrelevant are equal.
module AccEtaAllIrrelevant where

data _≡_ {A : Set} (a : A) : A → Set where
  refl : a ≡ a

data Bool : Set where
  true false : Bool

record U : Set where
  field .u : Bool

ok : (a b : U) → a ≡ b
ok a b = refl
