{-# OPTIONS --rewriting #-}
-- f 3 ↦ 0 must not fire on f 4 (checkPostponedEquations).
module RejLiteralPTermMismatch where
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
open import Agda.Builtin.Nat
postulate
  f : Nat → Nat
  r : f 3 ≡ 0
{-# REWRITE r #-}
t : f 4 ≡ 0
t = refl
