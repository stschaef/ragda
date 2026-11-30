{-# OPTIONS --rewriting #-}
-- Fail/RewriteRelationNotEnoughArguments.
module RejBuiltinRewriteTooFewArgs where
postulate
  A : Set → Set
{-# BUILTIN REWRITE A #-}
