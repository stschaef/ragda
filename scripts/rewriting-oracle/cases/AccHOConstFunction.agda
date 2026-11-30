{-# OPTIONS --rewriting #-}
-- K (λ _ → c) ↦ c: c must not depend on the bound variable.
module AccHOConstFunction where
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
data N : Set where
  z : N
  s : N → N
postulate
  K : (N → N) → N
  r : ∀ (c : N) → K (λ _ → c) ≡ c
{-# REWRITE r #-}
t : K (λ _ → s z) ≡ s z
t = refl
