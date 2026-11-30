module Lib.PsUse where

open import Agda.Builtin.Nat

-- Lib.Ps is checked earlier in the same process but not imported here.
-- (As an expression: on a left-hand side an unbound `two` is a variable.)
g : Nat
g = two
