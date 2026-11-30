{-# OPTIONS --rewriting -WnoRewriteVariablesBoundInSingleton #-}
-- F (λ _ → c) ↦ U against F _m is blocked on _m (reallyFree's Left), so
-- F _m = U is postponed, not failed; the second argument then solves
-- _m := λ _ → a and the rule fires.
module AccPLamConstBlockedThenSolved where
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
postulate
  N : Set
  a : N
  U : Set
  F : (N → N) → Set
  r : (c : N) → F (λ _ → c) ≡ U
{-# REWRITE r #-}
pair : {m : N → N} → F m ≡ U → m ≡ (λ _ → a) → Set
pair _ _ = N
t : Set
t = pair refl refl
