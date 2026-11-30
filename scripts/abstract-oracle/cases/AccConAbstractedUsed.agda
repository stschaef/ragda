module AccConAbstractedUsed where

data Bool : Set where
  true false : Bool

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

data _≡_ {A : Set} (x : A) : A → Set where
  refl : x ≡ x

data List (A : Set) : Set where
  []  : List A
  _∷_ : A → List A → List A

not : Bool → Bool
not true = false
not false = true

lem : (b : Bool) → not (not b) ≡ b
lem b with b
lem b | true = refl
lem b | false = refl
