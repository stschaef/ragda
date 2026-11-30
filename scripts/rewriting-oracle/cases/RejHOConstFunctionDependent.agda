{-# OPTIONS --rewriting #-}
-- K (λ _ → c) ↦ c must not fire on K (λ y → y): the bound y would escape
-- (reallyFree badVars).
module RejHOConstFunctionDependent where
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
data N : Set where
  z : N
  s : N → N
postulate
  K : (N → N) → N
  r : ∀ (c : N) → K (λ _ → c) ≡ c
{-# REWRITE r #-}
t : K (λ y → y) ≡ z
t = refl
