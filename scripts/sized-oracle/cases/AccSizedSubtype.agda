{-# OPTIONS --sized-types #-}
module AccSizedSubtype where

open import Agda.Builtin.Size

-- sizePolarity: Nat i ≤ Nat ∞ (covariant size index).
data Nat : Size → Set where
  zero : ∀ {i} → Nat (↑ i)
  suc  : ∀ {i} → Nat i → Nat (↑ i)
up : ∀ {i} → Nat i → Nat ∞
up n = n
