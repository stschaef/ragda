{-# OPTIONS --rewriting #-}
module RewriteOn where

-- The twin: with --rewriting the pragma is not ignored.
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
postulate
  A : Set
  a b : A
  eq : a ≡ b
{-# REWRITE eq #-}
