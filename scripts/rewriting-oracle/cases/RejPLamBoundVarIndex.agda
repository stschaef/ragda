{-# OPTIONS --rewriting #-}
-- is-fst (λ x y → x) ↦ true must not fire on λ a b → b: the bound
-- variable's de Bruijn index (PBoundVar 1, not 0) is what tells them apart.
module RejPLamBoundVarIndex where
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
open import Agda.Builtin.Bool
data N : Set where
  z : N
  s : N → N
postulate
  is-fst : (N → N → N) → Bool
  is-fst-true : is-fst (λ x y → x) ≡ true
{-# REWRITE is-fst-true #-}
t : is-fst (λ a b → b) ≡ true
t = refl
