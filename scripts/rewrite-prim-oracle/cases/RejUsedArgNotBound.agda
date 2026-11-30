{-# OPTIONS --rewriting #-}
module RejUsedArgNotBound where
-- Succeed/Issue1980: the proof uses x, which the left-hand side does not
-- bind (usedArgs, Rewriting.hs:376), so the rule is illegal and
-- true ≡ false stays unprovable.
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
funny : true ≡ false → true ≡ false
funny x = x
{-# REWRITE funny #-}
bad : true ≡ false
bad = refl
