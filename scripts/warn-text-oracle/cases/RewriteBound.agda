{-# OPTIONS --rewriting #-}
module RewriteBound where

-- The twin of RewriteUnbound: every variable bound, no warning.
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
postulate
  A : Set
  f : A → A → A
  r : (x y : A) → f x y ≡ x
{-# REWRITE r #-}
