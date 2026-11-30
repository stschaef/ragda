module RejNonTerminating where
open import Agda.Builtin.Nat
loop : Nat → Nat
loop x = loop x
