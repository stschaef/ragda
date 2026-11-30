{-# OPTIONS --rewriting #-}
module RejPrimRuleNotInjective where
-- cert-oracle's old RejConeHoleNotInjective, inlined: `fz` makes `f`
-- NotInjective, so `f _ = f zero` is stuck and `_` is unsolved.  If the
-- pragma dropped `fz`, `_ := zero` would be solved and this would pass.
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
postulate
  f    : Nat → Nat
  fz   : f zero ≡ zero
  x+0  : ∀ x → x + 0 ≡ x
{-# REWRITE x+0 fz #-}
foo : f _ ≡ f zero
foo = refl
