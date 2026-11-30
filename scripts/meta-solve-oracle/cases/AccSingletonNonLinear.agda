-- `X z z ≡ F z` at `z : Unit`: the repeated variable has a singleton type,
-- so either occurrence will do (checkLinearity, Issue 593).
module AccSingletonNonLinear where

data _≡_ {A : Set₁} (a : A) : A → Set where
  refl : a ≡ a

record Unit : Set where
  constructor unit

test : (F : Unit → Set) →
  let X : Unit → Unit → Set
      X = _
  in (z : Unit) → X z z ≡ F z
test F z = refl
