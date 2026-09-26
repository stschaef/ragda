module AccConNotMentioned where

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

data R : Set where
  mk : P false → R

foo : R → Set
foo (mk f0) with true
foo r | x = Nat
