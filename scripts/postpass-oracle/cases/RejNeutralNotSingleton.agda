module RejNeutralNotSingleton where

data Bool : Set where
  true false : Bool

record Unit : Set where

record R : Set where
  field
    u : Unit
    b : Bool

data _≡_ {A : Set} (x : A) : A → Set where
  refl : x ≡ x

same : (f g : Unit → R) → f ≡ g
same f g = refl
