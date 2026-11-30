{-# OPTIONS --rewriting #-}
-- Succeed/Issue1980's last rule: a lambda left-hand side is
-- LHSNotDefinitionOrConstructor, so the equation is not definitional.
module RejRuleLHSLambda where
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
postulate
  A : Set
  a : A
  f g : A → A
  f=g : (λ (x : A) → f a) ≡ g
{-# REWRITE f=g #-}
t : g a ≡ f a
t = refl
