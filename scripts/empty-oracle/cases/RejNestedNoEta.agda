module RejNestedNoEta where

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

record S : Set where
  no-eta-equality
  field
    v : ⊥

record R : Set where
  field
    s : S

f : R → ⊥
f ()
