{-# OPTIONS --rewriting #-}
module AccPrimRuleWithFz where
-- cert-oracle's old AccConeHoleRuleMissing, inlined: `x+0` (head the
-- primitive `_+_`) and `fz` declared by one pragma; `x+0` fires.
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
postulate
  f    : Nat → Nat
  fz   : f zero ≡ zero
  x+0  : ∀ x → x + 0 ≡ x
{-# REWRITE x+0 fz #-}
t : ∀ {x} → x + 0 ≡ x
t = refl
