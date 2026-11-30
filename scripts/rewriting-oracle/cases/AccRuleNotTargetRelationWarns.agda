{-# OPTIONS --rewriting #-}
-- Succeed/RewriteRuleNotTargetRelation: the relation itself named as a rule
-- is a warning, not an error.
module AccRuleNotTargetRelationWarns where
postulate
  A : Set
  R : A → A → Set
{-# BUILTIN REWRITE R #-}
{-# REWRITE R #-}
