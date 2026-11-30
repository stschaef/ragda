{-# OPTIONS --rewriting -WnoRewriteVariablesBoundInSingleton #-}
-- F (λ _ → c) ↦ U fires on λ x → s (k x): the bound x occurs in the whnf
-- s (k x), but reallyFree reduces the argument k x to z (Free/Reduce.hs
-- reduceIfFreeVars), so c := s z.
module AccPLamConstReallyFreeReduces where
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
data N : Set where
  z : N
  s : N → N
k : N → N
k _ = z
postulate
  U : Set
  F : (N → N) → Set
  r : (c : N) → F (λ _ → c) ≡ U
{-# REWRITE r #-}
t : F (λ x → s (k x)) ≡ U
t = refl
t' : (y : N) → F (λ x → s (s (k (s x)))) ≡ U
t' y = refl
