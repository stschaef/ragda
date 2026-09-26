module AccConAtOtherType where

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

h : (b : List Bool) → b ≡ [] → Set
h b p with [] {A = Nat}
h b p | w = Nat
