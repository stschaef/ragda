module RejDuplicateFieldFirstKept where

data Bool : Set where
  true false : Bool

data _≡_ {A : Set} (x : A) : A → Set where
  refl : x ≡ x

record D : Set where
  field x : Bool

d : D
d = record { x = true ; x = false }

-- The first assignment is the field's value, not the second.
second : D.x d ≡ false
second = refl
