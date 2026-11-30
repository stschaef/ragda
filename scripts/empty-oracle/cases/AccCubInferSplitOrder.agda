{-# OPTIONS --cubical #-}
module AccCubInferSplitOrder where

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

record ⊤ : Set where

_≤_ : Nat → Nat → Set
zero  ≤ _     = ⊤
suc m ≤ zero  = ⊥
suc m ≤ suc n = m ≤ n

≤-trans : ∀ {k m n} → k ≤ m → m ≤ n → k ≤ n
≤-trans {zero} _ _ = _
≤-trans {suc k} {suc m} {suc n} = ≤-trans {k} {m} {n}
