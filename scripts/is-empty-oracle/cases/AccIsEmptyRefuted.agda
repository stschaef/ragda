-- The sibling that is decided at once: `zero ≡ suc zero` splits with a
-- Conflict, the covering is empty, and no constraint is posted.
module AccIsEmptyRefuted where

data ⊥ : Set where

data Nat : Set where
  zero : Nat
  suc  : Nat -> Nat

data _≡_ {A : Set} (x : A) : A -> Set where
  refl : x ≡ x

f : zero ≡ suc zero -> ⊥
f ()
