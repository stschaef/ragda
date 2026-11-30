module RejMissingSolvedInMutualTwice where
data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

data _≡_ {A : Set} (x : A) : A → Set where
  refl : x ≡ x

record R : Set where
  field f : Nat

mutual
  r : R
  r = record {}

  test : R.f r ≡ zero
  test = refl

  test2 : R.f r ≡ suc zero
  test2 = refl
