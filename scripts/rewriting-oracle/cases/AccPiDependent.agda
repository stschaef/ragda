{-# OPTIONS --rewriting #-}
-- F ((x : A) → B x) ↦ U: B is a pattern variable applied to the bound x
-- under the PPi binder; it matches λ n → P n.
module AccPiDependent where
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
postulate
  N U : Set
  P : N → Set
  F : Set → Set
  r : (A : Set) (B : A → Set) → F ((x : A) → B x) ≡ U
{-# REWRITE r #-}
t : F ((n : N) → P n) ≡ U
t = refl
