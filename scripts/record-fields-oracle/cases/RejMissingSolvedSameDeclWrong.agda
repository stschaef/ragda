module RejMissingSolvedSameDeclWrong where
data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

data _≡_ {A : Set} (x : A) : A → Set where
  refl : x ≡ x

record R : Set where
  field f : Nat

record Σ (A : Set) (B : A → Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B fst

p : Σ R (λ x → R.f x ≡ suc zero)
p = record {} , refl

check : R.f (Σ.fst p) ≡ zero
check = refl
