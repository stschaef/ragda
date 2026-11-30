{-# OPTIONS --sized-types #-}
module AccSizedDiv where

open import Agda.Builtin.Size

-- Size-based termination (compareVarVar's isBounded, usable size vars).
data Nat : Size → Set where
  zero : ∀ {i} → Nat (↑ i)
  suc  : ∀ {i} → Nat i → Nat (↑ i)
minus : ∀ {i} → Nat i → Nat ∞ → Nat i
minus zero    y       = zero
minus x       zero    = x
minus (suc x) (suc y) = minus x y
div : ∀ {i} → Nat i → Nat ∞ → Nat i
div zero    y = zero
div (suc x) y = suc (div (minus x y) y)
