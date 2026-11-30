module RejMissingAllUnsolvable where
data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

data _≡_ {A : Set} (x : A) : A → Set where
  refl : x ≡ x

record E : Set where
  field
    a : Nat
    b : Nat

e : E
e = record { }

check : E.a e ≡ E.b e
check = refl
