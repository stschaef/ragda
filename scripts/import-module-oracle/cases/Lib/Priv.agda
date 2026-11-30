module Lib.Priv where

open import Agda.Builtin.Bool

private
  hidden : Bool
  hidden = true

visible : Bool
visible = hidden
