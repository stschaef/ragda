{-# OPTIONS --rewriting #-}
-- Shared by RejSiblingRuleLeak / AccSiblingRuleImported.
module RewSibC where
open import Agda.Builtin.Equality public
open import Agda.Builtin.Equality.Rewrite public
data N : Set where
  a b : N
postulate
  f : N → N
