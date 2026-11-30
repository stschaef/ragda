{-# OPTIONS --cubical #-}
module AccCubInferFinZero where

data ⊥ : Set where

data Bool : Set where
  false true : Bool

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

data Fin : Nat → Set where
  fzero : {n : Nat} → Fin (suc n)
  fsuc  : {n : Nat} → Fin n → Fin (suc n)

data Vec (A : Set) : Nat → Set where
  []  : Vec A zero
  _∷_ : {n : Nat} → A → Vec A n → Vec A (suc n)

data _≡_ {A : Set} (x : A) : A → Set where
  refl : x ≡ x

open import Agda.Builtin.Cubical.Path renaming (_≡_ to Path≡)

data List (A : Set) : Set where
  []  : List A
  _∷_ : A → List A → List A

length : {A : Set} → List A → Nat
length [] = zero
length (_ ∷ xs) = suc (length xs)

lookup : {A : Set} (xs : List A) → Fin (length xs) → A
lookup (x ∷ xs) fzero    = x
lookup (x ∷ xs) (fsuc i) = lookup xs i
