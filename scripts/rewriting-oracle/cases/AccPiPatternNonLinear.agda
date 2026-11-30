{-# OPTIONS --rewriting #-}
-- F (A → A) ↦ U fires on N → N: the second A sits under the PPi binder,
-- unapplied, and is compared with the first at telePi [] Set (tellSub).
module AccPiPatternNonLinear where
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
postulate
  N U : Set
  F : Set → Set
  r : (A : Set) → F (A → A) ≡ U
{-# REWRITE r #-}
t : F (N → N) ≡ U
t = refl
