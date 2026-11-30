{-# OPTIONS --rewriting #-}
-- No BUILTIN REWRITE: getBuiltinRewriteRelations is a hard error
-- (NoBindingForBuiltin), not a dropped rule.
module RejRuleNoBuiltinRewrite where
open import Agda.Builtin.Equality
postulate
  A : Set
  a b : A
  ab : a ≡ b
{-# REWRITE ab #-}
