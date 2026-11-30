{-# OPTIONS --rewriting #-}
-- A rule named twice is DuplicateRewriteRule, a warning; the rule stays.
module AccDuplicateRuleWarns where
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
data N : Set where
  z : N
  s : N → N
postulate
  f : N → N
  fz : f z ≡ s z
{-# REWRITE fz #-}
{-# REWRITE fz #-}
t : f z ≡ s z
t = refl
