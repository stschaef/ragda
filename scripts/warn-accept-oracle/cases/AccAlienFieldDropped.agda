module AccAlienFieldDropped where

data Bool : Set where
  true false : Bool

data _≡_ {A : Set} (x : A) : A → Set where
  refl : x ≡ x

record D : Set where
  field x : Bool

-- An alien field is dropped with a warning; the record is its real fields.
d : D
d = record { x = true ; y = false }

u : D
u = record d { z = false ; x = false }

real : D.x d ≡ true
real = refl

updated : D.x u ≡ false
updated = refl
