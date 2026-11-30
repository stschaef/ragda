module Lib.InstUse where

open import Agda.Builtin.Bool
open import Lib.InstClass

-- Lib.InstGiven's instance is checked earlier in the same process (the row
-- imports it first) but is not imported here, so it is not in scope.
x : Bool
x = default
