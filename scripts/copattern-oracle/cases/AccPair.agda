-- The baseline: does a copattern definition reach exit 0 at all?
--
-- `no-eta-equality` keeps the case about copatterns rather than about eta: with
-- eta on, `p` could also be built by a record expression and the row would stop
-- measuring `splitRest`.  Read this row with the `Rej*` column or not at all —
-- a port that refuses every copattern passes every must-fail in this suite.
module AccPair where

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

record Pair : Set where
  no-eta-equality
  field
    fst : Nat
    snd : Nat
open Pair

p : Pair
fst p = zero
snd p = suc zero
