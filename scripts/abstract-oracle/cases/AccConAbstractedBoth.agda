module AccConAbstractedBoth where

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

postulate P : Bool → Set

k : (p : P true) → P true
k p with true
k p | false = p
k p | true = p
