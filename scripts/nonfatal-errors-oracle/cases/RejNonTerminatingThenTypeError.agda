module RejNonTerminatingThenTypeError where
open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
-- Checking goes on after the warning; the later hard error does not take
-- the tag.
loop : Nat → Nat
loop x = loop x
x : Nat
x = true
