{-# OPTIONS --rewriting #-}
module RewriteDuplicate where

-- DuplicateRewriteRule: at the name in the pragma, under the pragma frame.
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
postulate
  A : Set
  a b : A
  eq : a ≡ b
{-# REWRITE eq #-}
{-# REWRITE eq #-}
