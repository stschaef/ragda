{-# OPTIONS --rewriting #-}
-- A valid rule on a postulate; refl holds only because it fires.
-- Pending (exit 86) until rules are checked and applied.
module AccValidRuleFires where
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
data N : Set where
  z : N
  s : N → N
postulate
  f : N → N
  fz : f z ≡ s z
{-# REWRITE fz #-}
t : f z ≡ s z
t = refl
