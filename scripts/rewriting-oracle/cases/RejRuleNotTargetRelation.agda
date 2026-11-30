{-# OPTIONS --rewriting #-}
-- The rule's type ends in _≡_, which is not the bound rewrite relation, so
-- DoesNotTargetRewriteRelation drops it and refl must fail.
module RejRuleNotTargetRelation where
open import Agda.Builtin.Equality
data N : Set where
  z : N
  s : N → N
postulate
  R : N → N → Set
  f : N → N
  fz : f z ≡ s z
{-# BUILTIN REWRITE R #-}
{-# REWRITE fz #-}
t : f z ≡ s z
t = refl
