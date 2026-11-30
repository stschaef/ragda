module Lib.InstGiven where

open import Agda.Builtin.Bool
open import Lib.InstClass

instance
  defaultBool : Default Bool
  defaultBool = record { default = true }
