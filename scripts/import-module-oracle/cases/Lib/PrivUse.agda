module Lib.PrivUse where

open import Agda.Builtin.Bool
open import Lib.Priv

-- `hidden` is private to Lib.Priv.
x : Bool
x = hidden
