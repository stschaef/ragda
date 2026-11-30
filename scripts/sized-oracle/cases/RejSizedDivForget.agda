{-# OPTIONS --sized-types #-}
module RejSizedDivForget where

open import Agda.Builtin.Size

-- As AccSizedDiv, but the recursive argument has lost its size.
data Nat : Size → Set where
  zero : ∀ {i} → Nat (↑ i)
  suc  : ∀ {i} → Nat i → Nat (↑ i)
forget : ∀ {i} → Nat i → Nat ∞
forget n = n
minus : ∀ {i} → Nat i → Nat ∞ → Nat i
minus zero    y       = zero
minus x       zero    = x
minus (suc x) (suc y) = minus x y
div : Nat ∞ → Nat ∞ → Nat ∞
div zero    y = zero
div (suc x) y = suc (div (forget (minus x y)) y)
