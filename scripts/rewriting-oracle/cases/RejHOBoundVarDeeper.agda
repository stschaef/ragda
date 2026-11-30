{-# OPTIONS --rewriting #-}
module RejHOBoundVarDeeper where
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
data N : Set where
  z : N
  s : N → N
postulate
  D : (N → N) → N
  r : D (λ x → s x) ≡ z
{-# REWRITE r #-}
t : D (λ x → s (s x)) ≡ z
t = refl
