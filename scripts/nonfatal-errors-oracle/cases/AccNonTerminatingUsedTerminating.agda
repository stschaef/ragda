module AccNonTerminatingUsedTerminating where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
-- A TERMINATING function unfolds, so the proof below checks.
{-# TERMINATING #-}
f : Nat → Nat
f zero = zero
f (suc x) = f (suc x)
p : f 0 ≡ 0
p = refl
