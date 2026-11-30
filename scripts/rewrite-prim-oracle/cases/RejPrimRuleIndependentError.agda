{-# OPTIONS --rewriting #-}
module RejPrimRuleIndependentError where
-- cert-oracle's old RejConeHoleIndependentError, inlined: an error that has
-- nothing to do with the rules.
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
postulate
  f    : Nat → Nat
  fz   : f zero ≡ zero
  x+0  : ∀ x → x + 0 ≡ x
{-# REWRITE x+0 fz #-}
bad : zero ≡ suc zero
bad = refl
