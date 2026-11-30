{-# OPTIONS --rewriting #-}
-- A rule declared in module M (x : A) is over (x : A) globally, but inside M
-- it is instantiated to M's parameter (instantiateRewriteRule,
-- Monad/Signature.hs:1509): f x ↦ g x there says nothing about f y
-- (Fail/Issue1652).
module RejRuleModuleParamFixed where
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
postulate
  A B : Set
  f g : A → B
module M (x : A) where
  postulate
    rx : f x ≡ g x
  {-# REWRITE rx #-}
  t : (y : A) → f y ≡ g y
  t y = refl
