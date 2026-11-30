module Lib where

open import Agda.Builtin.Nat

record R : Set where
  field
    a : Nat
    b : Nat

{-# NON_COVERING #-}
r : R
R.a r = 0
