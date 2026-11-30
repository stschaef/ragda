-- `X z z ≡ z` at `z : Bool`: not a singleton, so the spine is genuinely
-- non-linear and agda leaves X unsolved.  Healing it anyway would pick
-- one occurrence arbitrarily.
module RejNonSingletonNonLinear where

data _≡_ {A : Set} (a : A) : A → Set where
  refl : a ≡ a

data Bool : Set where
  true false : Bool

test : let X : Bool → Bool → Bool
           X = _
       in (z : Bool) → X z z ≡ z
test z = refl
