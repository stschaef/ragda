module Lib where

open import Agda.Builtin.Bool
open import Agda.Builtin.Nat

{-# NON_COVERING #-}
f : Bool → Nat → Nat
f true y = y
