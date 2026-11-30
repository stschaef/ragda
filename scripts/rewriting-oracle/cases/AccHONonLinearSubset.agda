{-# OPTIONS --rewriting #-}
-- NonLinMatch.hs PVar applied to a proper subset of the bound variables,
-- bound twice: X x and X y, each λ z → h z.
module AccHONonLinearSubset where
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
postulate
  A : Set
  b : A
  h : A → A
  F : (A → A → A) → (A → A → A) → A
  r : (X : A → A) → F (λ x y → X x) (λ x y → X y) ≡ b
{-# REWRITE r #-}
t : F (λ x y → h x) (λ x y → h y) ≡ b
t = refl
