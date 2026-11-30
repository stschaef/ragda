{-# OPTIONS --rewriting #-}
-- Fail/RewriteNondeterministic: rules for a head are tried newest first
-- (insertWith mappend), so f a rewrites by f x ↦ c, and f a ≡ b fails.
module RejRuleOrderNewestFirst where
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
test₁ : f a ≡ b
test₁ = refl
