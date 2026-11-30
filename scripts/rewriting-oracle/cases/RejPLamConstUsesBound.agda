{-# OPTIONS --rewriting -WnoRewriteVariablesBoundInSingleton #-}
-- is-const (λ _ → x) ↦ true must not fire on λ y → s y: the bound variable
-- occurs in the body, so x cannot be strengthened out of it (reallyFree).
module RejPLamConstUsesBound where
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
open import Agda.Builtin.Bool
data N : Set where
  z : N
  s : N → N
postulate
  is-const : (N → N) → Bool
  is-const-true : (x : N) → is-const (λ _ → x) ≡ true
{-# REWRITE is-const-true #-}
t : is-const (λ y → s y) ≡ true
t = refl
