{-# OPTIONS --rewriting #-}
module RewriteNonConfluent where

open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite

postulate
  A     : Set
  a b c : A
  r1    : a ≡ b
  r2    : a ≡ c
{-# REWRITE r1 r2 #-}
