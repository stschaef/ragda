open import Agda.Builtin.Bool
open import RejOpenInstanceLoopLib.C
module RejOpenInstanceLoopLib.CInst {b : Bool} where
instance
  i : C b
  i = record { c = true }
