{-# OPTIONS --rewriting #-}
-- AccHONonLinearSubset with a different function in the second argument.
module RejHONonLinearSubset where
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
postulate
  A : Set
  b : A
  h k : A → A
  F : (A → A → A) → (A → A → A) → A
  r : (X : A → A) → F (λ x y → X x) (λ x y → X y) ≡ b
{-# REWRITE r #-}
t : F (λ x y → h x) (λ x y → k y) ≡ b
t = refl
