module RejPartialBeforeNonTerminating where
open import Agda.Builtin.Bool
-- The coverage warning has the smaller range, so it is the first printed.
f : Bool → Bool
f true = false
loop : Bool → Bool
loop x = loop x
