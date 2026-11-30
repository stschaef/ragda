module RejMissingHiddenUnsolved where
data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

data _≡_ {A : Set} (x : A) : A → Set where
  refl : x ≡ x

record R : Set where
  field
    {h} : Nat
    g   : Nat

r : R
r = record { g = zero }
