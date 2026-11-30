module Constraints where

open import Agda.Primitive

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

data _≡_ {A : Set} (x : A) : A → Set where
  refl : x ≡ x

postulate
  F : (ℓ : Level) → Set ℓ

G : (a b c : Level) → Set {!!}
G a b c = F a → F b → F c

h : (n : Nat) → Nat
h n = {!!}

k : (n : Nat) → ({!!} ≡ suc n)
k n = refl

j : (n : Nat) → Nat
j n = {!!}
