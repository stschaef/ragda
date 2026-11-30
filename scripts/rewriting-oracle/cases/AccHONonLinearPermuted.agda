{-# OPTIONS --rewriting #-}
-- NonLinMatch.hs PVar with bound variables in another order: the second
-- binding of X is λ y x → …, compared at telePi (permuteContext perm k).
module AccHONonLinearPermuted where
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
postulate
  A : Set
  b : A
  h : A → A → A
  F : (A → A → A) → (A → A → A) → A
  r : (X : A → A → A) → F (λ x y → X x y) (λ x y → X y x) ≡ b
{-# REWRITE r #-}
t : F (λ x y → h x y) (λ x y → h y x) ≡ b
t = refl
