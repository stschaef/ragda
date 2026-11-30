module TopTelWithBase where

-- Helper of the {Acc,Rej}TopTelWith rows (not a row itself).
open import Agda.Builtin.Nat public
open import Agda.Builtin.Bool public
open import Agda.Builtin.Equality public

module S (n : Nat) where
  val : Nat
  val = n + n
