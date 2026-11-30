{-# OPTIONS --rewriting --local-confluence-check #-}
-- Succeed/Issue4383's shape: a rule of a parameterised module checked
-- against itself under inTopContext, where moduleParamsToApply is [].
module AccLocalParamModuleSelf where
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
module _ (A : Set) where
  postulate
    D : Set
    f : D → D → D
    r : (x y z : D) → f x (f y z) ≡ f x z
  {-# REWRITE r #-}
  module _ (x y y₁ z : D) where
    _ : f x (f y₁ z) ≡ f x (f y z)
    _ = refl
