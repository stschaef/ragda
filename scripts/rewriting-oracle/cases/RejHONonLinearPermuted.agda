{-# OPTIONS --rewriting #-}
-- AccHONonLinearPermuted with the second argument not swapped: X is bound
-- to h and to λ x y → h y x, which are not equal.
module RejHONonLinearPermuted where
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
postulate
  A : Set
  b : A
  h : A → A → A
  F : (A → A → A) → (A → A → A) → A
  r : (X : A → A → A) → F (λ x y → X x y) (λ x y → X y x) ≡ b
{-# REWRITE r #-}
t : F (λ x y → h x y) (λ x y → h x y) ≡ b
t = refl
