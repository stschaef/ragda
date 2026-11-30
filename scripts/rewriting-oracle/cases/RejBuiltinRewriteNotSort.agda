{-# OPTIONS --rewriting #-}
-- Fail/RewriteRelationNotSort.
module RejBuiltinRewriteNotSort where
postulate
  A : Set
  a : A → A → A
{-# BUILTIN REWRITE a #-}
