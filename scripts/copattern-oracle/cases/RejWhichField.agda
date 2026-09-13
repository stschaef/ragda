-- MUST FAIL, and it is the one that would be a proof of `Empty`.
--
-- `fst r = false`, so `snd r : T false = Empty`, and `unit` does not inhabit
-- it.  A checker that computed the copattern's target from the *wrong* field
-- — or that failed to substitute `self` into `snd`'s type — would see
-- `snd r : T (fst r)` unreduced, or `T true = Unit`, and accept.
--
-- If this file is accepted, `boom` below is a closed inhabitant of `Empty`.
module RejWhichField where

data Bool : Set where
  true  : Bool
  false : Bool

record Unit : Set where
  constructor unit

data Empty : Set where

T : Bool → Set
T true  = Unit
T false = Empty

record Dep : Set where
  no-eta-equality
  field
    fst : Bool
    snd : T fst
open Dep

r : Dep
fst r = false
snd r = unit

boom : Empty
boom = snd r
