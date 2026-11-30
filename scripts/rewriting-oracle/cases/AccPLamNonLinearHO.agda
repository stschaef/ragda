{-# OPTIONS --rewriting #-}
-- A higher-order pattern variable bound twice, P (lam f) (lam f) ↦ true,
-- fires when both bindings agree (as functions: λ x → s x and s).
module AccPLamNonLinearHO where
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
data N : Set where
  z : N
  s : N → N
postulate
  F : Set
  lam : (N → N) → F
  P : F → F → Bool
  r : (f : N → N) → P (lam (λ x → f x)) (lam (λ x → f x)) ≡ true
{-# REWRITE r #-}
t : P (lam s) (lam (λ x → s x)) ≡ true
t = refl
