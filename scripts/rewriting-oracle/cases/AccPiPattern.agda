{-# OPTIONS --rewriting #-}
-- F (A → B) ↦ U: the argument is a Pi, so patternFrom builds PPi (PVar A)
-- (PVar B) (NonLinPattern.hs:207) and the matcher's PPi arm decomposes
-- N → M (NonLinMatch.hs:370).
module AccPiPattern where
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
postulate
  N M U : Set
  F : Set → Set
  r : (A B : Set) → F (A → B) ≡ U
{-# REWRITE r #-}
t : F (N → M) ≡ U
t = refl
t' : (X : Set) → F (X → X → N) ≡ U
t' X = refl
