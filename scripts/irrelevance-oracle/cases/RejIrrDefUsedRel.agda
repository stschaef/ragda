-- The twin: an irrelevant definition used in a relevant one.
module RejIrrDefUsedRel where

open import Agda.Builtin.Nat

postulate
  .a : Nat

.b : Nat
b = suc a

d : Nat
d = b
