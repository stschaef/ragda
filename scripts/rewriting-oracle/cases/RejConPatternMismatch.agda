{-# OPTIONS --rewriting #-}
-- g (s x) ↦ x must not fire on g z.
module RejConPatternMismatch where
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
data N : Set where
  z : N
  s : N → N
postulate
  g : N → N
  r : ∀ x → g (s x) ≡ x
{-# REWRITE r #-}
t : g z ≡ z
t = refl
