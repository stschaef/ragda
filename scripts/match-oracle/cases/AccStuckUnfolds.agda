module AccStuckUnfolds where

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

data Bool : Set where
  true false : Bool

data _≡_ {A : Set} (x : A) : A → Set where
  refl : x ≡ x

data D : Nat → Set where
  c : ∀ {n} → Nat → D n

f : Nat → D (suc (suc zero)) → Nat
f x (c m) = x

g : Bool → Nat → Nat
g true  zero    = zero
g true  (suc n) = zero
g false zero    = suc zero
g false (suc n) = suc zero

right : (n : Nat) → g true (suc n) ≡ g true zero
right n = refl
