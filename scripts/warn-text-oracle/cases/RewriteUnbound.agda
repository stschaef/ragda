{-# OPTIONS --rewriting #-}
module RewriteUnbound where

-- RewriteVariablesNotBoundByLHS: one variable, then two.
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
postulate
  A : Set
  f : A → A
  r₁ : (x y : A) → f x ≡ x
  g : A → A
  r₂ : (x y z : A) → g y ≡ y
{-# REWRITE r₁ #-}
{-# REWRITE r₂ #-}
