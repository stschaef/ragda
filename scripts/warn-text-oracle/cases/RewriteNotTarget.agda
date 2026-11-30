{-# OPTIONS --rewriting #-}
module RewriteNotTarget where

-- RewriteDoesNotTargetRewriteRelation.
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
postulate
  A : Set
  p : A
{-# REWRITE p #-}
