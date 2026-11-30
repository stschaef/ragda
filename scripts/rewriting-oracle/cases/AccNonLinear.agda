{-# OPTIONS --rewriting #-}
-- A non-linear rule: f x x ↦ z fires when both arguments are equal.
module AccNonLinear where
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
data N : Set where
  z : N
  s : N → N
postulate
  f : N → N → N
  r : ∀ x → f x x ≡ z
{-# REWRITE r #-}
t : ∀ y → f (s y) (s y) ≡ z
t y = refl
