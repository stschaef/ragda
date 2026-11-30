module RejTermOnData where
open import Agda.Builtin.Nat
{-# TERMINATING #-}
data D : Set where
  d : D
g : Nat → Nat
g n = g n
