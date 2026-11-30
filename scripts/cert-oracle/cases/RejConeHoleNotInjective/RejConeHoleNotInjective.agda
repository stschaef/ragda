{-# OPTIONS --rewriting #-}
module RejConeHoleNotInjective where

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import HoleLib

-- `fz` makes `f` NotInjective in agda, so `f _ = f zero` (that is,
-- `f _ = zero`) is stuck and `_` is reported [UnsolvedMetaVariables].
-- Without the rule `f` is a rigid postulate, `_ := zero` is solved, and
-- every post-pass of this module discharges: only the holey-cone
-- revocation in `verdict_in_cone` stands between this and an exit 0.
foo : f _ ≡ f zero
foo = refl
