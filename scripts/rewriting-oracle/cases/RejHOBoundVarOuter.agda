{-# OPTIONS --rewriting #-}
-- D (λ x → s x) ↦ z must not fire on D (λ x → s c): c is not the bound x.
module RejHOBoundVarOuter where
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
data N : Set where
  z : N
  s : N → N
postulate
  D : (N → N) → N
  r : D (λ x → s x) ≡ z
{-# REWRITE r #-}
t : ∀ c → D (λ x → s c) ≡ z
t c = refl
