{-# OPTIONS --rewriting #-}
-- D (λ x → s x) ↦ z: a bound variable in the pattern (PBoundVar).
module AccHOBoundVar where
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
data N : Set where
  z : N
  s : N → N
postulate
  D : (N → N) → N
  r : D (λ x → s x) ≡ z
{-# REWRITE r #-}
t1 : D s ≡ z
t1 = refl
t2 : D (λ y → s y) ≡ z
t2 = refl
