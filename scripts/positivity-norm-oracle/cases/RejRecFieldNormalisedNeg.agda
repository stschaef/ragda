{-# OPTIONS --guardedness #-}
-- Twin of AccRecFieldNormalised: the normalised field type has `B` to the
-- left of an arrow.
module RejRecFieldNormalisedNeg where

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

data ⊥ : Set where

_^_ : (Set → Set) → Nat → Set → Set
(F ^ zero)  A = A
(F ^ suc n) A = F ((F ^ n) A)

record B (A : Set) : Set where
  coinductive
  field f : (B ^ suc (suc zero)) A → ⊥
