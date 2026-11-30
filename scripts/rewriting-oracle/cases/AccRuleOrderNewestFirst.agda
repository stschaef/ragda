{-# OPTIONS --rewriting #-}
module AccRuleOrderNewestFirst where
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
postulate
  A : Set
  f : A → A
  a b c : A
  fa-to-b : f a ≡ b
  fx-to-c : ∀ x → f x ≡ c
{-# REWRITE fa-to-b #-}
{-# REWRITE fx-to-c #-}
test₁ : f a ≡ c
test₁ = refl
