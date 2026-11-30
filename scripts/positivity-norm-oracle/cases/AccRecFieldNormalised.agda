{-# OPTIONS --guardedness #-}
-- Succeed/Bush's record half (issue #1899): the field type is normalised
-- before occurrence analysis, so `(B ^ 3) A` is `B (B (B A))`.
module AccRecFieldNormalised where

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

_^_ : (Set → Set) → Nat → Set → Set
(F ^ zero)  A = A
(F ^ suc n) A = F ((F ^ n) A)

record B (A : Set) : Set where
  coinductive
  field f : (B ^ suc (suc (suc zero))) A
