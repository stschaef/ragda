{-# OPTIONS --rewriting -WnoRewriteVariablesBoundInSingleton #-}
-- is-const (λ _ → x) ↦ true: x is PVar x [] under the lambda, matched only
-- when the body does not mention the bound variable (reallyFree).
module AccPLamConst where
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
t : is-const (λ _ → s z) ≡ true
t = refl
t' : (y : N) → is-const (λ _ → s y) ≡ true
t' y = refl
