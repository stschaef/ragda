{-# OPTIONS --cubical #-}
module AccCubInferAfterInterval where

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

open import Agda.Primitive.Cubical using (I)

data FinF (X : Set) : Set where
  zero : FinF X
  suc  : X → FinF X

f : I → FinF ⊥ → Bool
f i zero = true

g : I → FinF ⊥ → Bool
g i = λ { zero → true }
