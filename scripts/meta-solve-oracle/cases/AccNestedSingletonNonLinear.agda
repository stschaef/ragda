-- Hereditarily singleton: the only field is itself a singleton record, and
-- the variable sits under a function type (`isSingletonType`'s telView), so
-- `X z z` is healed.
module AccNestedSingletonNonLinear where

data _≡_ {A : Set₁} (a : A) : A → Set where
  refl : a ≡ a

record Unit : Set where
  constructor unit

record S : Set where
  constructor s
  field u : Unit

data Bool : Set where
  true false : Bool

test : (F : (Bool → S) → Set) →
  let X : (Bool → S) → (Bool → S) → Set
      X = _
  in (z : Bool → S) → X z z ≡ F z
test F z = refl
