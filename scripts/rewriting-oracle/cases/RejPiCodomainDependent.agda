{-# OPTIONS --rewriting #-}
-- F (A → B) ↦ U: B is not applied to the PPi's bound variable, so it
-- cannot match the dependent codomain P n (reallyFree under the binder).
module RejPiCodomainDependent where
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
postulate
  N U : Set
  P : N → Set
  F : Set → Set
  r : (A B : Set) → F (A → B) ≡ U
{-# REWRITE r #-}
t : F ((n : N) → P n) ≡ U
t = refl
