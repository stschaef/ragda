{-# OPTIONS --sized-types #-}
module RejSizedSupertype where

open import Agda.Builtin.Size

data Nat : Size → Set where
  zero : ∀ {i} → Nat (↑ i)
  suc  : ∀ {i} → Nat i → Nat (↑ i)
down : ∀ {i} → Nat ∞ → Nat i
down n = n
