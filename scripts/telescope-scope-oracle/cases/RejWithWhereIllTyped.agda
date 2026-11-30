module RejWithWhereIllTyped where

-- The `where` block of a clause with a `with` is checked (agda: an error in
-- `bad`); dropping it accepts the file.
open import Agda.Builtin.Nat

f : Nat → Nat
f x with x where
  bad : Nat
  bad = Set
f x | y = y
