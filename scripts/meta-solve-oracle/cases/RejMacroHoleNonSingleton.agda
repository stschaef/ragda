-- As AccMacroHoleSingleton at a type with two inhabitants: the hole is not
-- expanded and stays unsolved.
module RejMacroHoleNonSingleton where

open import Agda.Builtin.Unit
open import Agda.Builtin.Bool
open import Agda.Builtin.Reflection

macro
  nothing : Term → TC ⊤
  nothing goal = returnTC _

bad : Bool
bad = nothing
