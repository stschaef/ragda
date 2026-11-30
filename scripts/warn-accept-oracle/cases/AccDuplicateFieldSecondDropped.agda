module AccDuplicateFieldSecondDropped where

data Bool : Set where
  true false : Bool

data _≡_ {A : Set} (x : A) : A → Set where
  refl : x ≡ x

record D : Set where
  field x : Bool

-- orderFields keeps the FIRST assignment of a field; the second is dropped
-- without being checked (it is not even a Bool here).
d : D
d = record { x = true ; x = D }

first : D.x d ≡ true
first = refl
