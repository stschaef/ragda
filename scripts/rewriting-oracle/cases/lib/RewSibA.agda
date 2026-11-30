{-# OPTIONS --rewriting #-}
-- The rule f a ↦ b, for RejSiblingRuleLeak / AccSiblingRuleImported.
module RewSibA where
open import RewSibC
postulate
  r : f a ≡ b
{-# REWRITE r #-}
