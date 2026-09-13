-- MUST FAIL: a projection of a *different* record used on the left.
-- `other` is a field of `Q`, not of `Pair`; `disambiguateProjection`'s
-- `List.find ((d ==) . unDom) fs` must not find it among `Pair`'s fields.
module RejWrongRecord where

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

record Pair : Set where
  no-eta-equality
  field
    fst : Nat
    snd : Nat
open Pair

record Q : Set where
  no-eta-equality
  field
    other : Nat
open Q

p : Pair
fst p   = zero
snd p   = zero
other p = zero
