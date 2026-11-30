module AccNeutralSingleton where

data Bool : Set where
  true false : Bool

record Unit : Set where

record R : Set where
  field
    u : Unit
    v : Bool → Unit

data _≡_ {A : Set} (x : A) : A → Set where
  refl : x ≡ x

same : (f g : Unit → R) → f ≡ g
same f g = refl

same' : (f g : Bool → Unit) → f ≡ g
same' f g = refl
