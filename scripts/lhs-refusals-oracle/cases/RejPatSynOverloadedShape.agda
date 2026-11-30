module RejPatSynOverloadedShape where

-- Two synonyms of one name and different shapes: CannotResolveAmbiguousPatternSynonym.

open import Agda.Builtin.Nat

module M1 where
  pattern p = zero

module M2 where
  pattern p = suc zero

open M1
open M2

f : Nat → Nat
f p = 0
f _ = 1
