module AccMissingRecordWhere where
data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

data _≡_ {A : Set} (x : A) : A → Set where
  refl : x ≡ x

record D : Set where
  field
    a : Nat
    b : a ≡ suc (suc zero)

d : D
d = record where
  b = refl

check : D.a d ≡ suc (suc zero)
check = refl
