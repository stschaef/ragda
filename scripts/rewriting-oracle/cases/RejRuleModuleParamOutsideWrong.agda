{-# OPTIONS --rewriting #-}
-- Outside M the rule f x ↦ g x is general in x, and gives f y = g y; it
-- does not give f y = h y.
module RejRuleModuleParamOutsideWrong where
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
postulate
  A B : Set
  f g h : A → B
module M (x : A) where
  postulate
    rx : f x ≡ g x
  {-# REWRITE rx #-}
t : (y : A) → f y ≡ h y
t y = refl
