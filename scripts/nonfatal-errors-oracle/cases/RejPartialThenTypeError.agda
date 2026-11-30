module RejPartialThenTypeError where
open import Agda.Builtin.Bool
open import Agda.Builtin.Nat
-- Checking goes on after the warning; the later hard error does not take
-- the tag.
f : Bool → Bool
f true = false
x : Nat
x = true
