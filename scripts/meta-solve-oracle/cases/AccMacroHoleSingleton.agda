-- Issue4585's shape: a macro whose tactic never fills its hole.  The hole
-- has type ⊤, so `newValueMeta` eta-expands it to `tt` before the tactic runs.
module AccMacroHoleSingleton where

open import Agda.Builtin.Unit
open import Agda.Builtin.Reflection

macro
  nothing : Term → TC ⊤
  nothing goal = returnTC _

ok : ⊤
ok = nothing
