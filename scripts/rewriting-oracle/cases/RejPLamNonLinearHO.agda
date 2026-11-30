{-# OPTIONS --rewriting #-}
-- A higher-order pattern variable bound twice, P (lam f) (lam f) ↦ true:
-- the second binding is compared with the first at telePi tel t
-- (NonLinMatch.hs tellSub), so λ x → s x and λ x → x do not match.
module RejPLamNonLinearHO where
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
t : P (lam s) (lam (λ x → x)) ≡ true
t = refl
