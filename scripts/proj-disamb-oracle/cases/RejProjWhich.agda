-- `AccProjWhich` with the principal argument `r` instead of `s`: `R.f r`
-- is `false`, so `T (f r)` is empty.  Exit 0 here means a wrong pick
-- (`S.f` on an `R` would not even type-check, so really it would mean `T _`
-- was never reduced).
module RejProjWhich where

data Bool : Set where
  true false : Bool

data Empty : Set where

record Unit : Set where
  constructor unit

T : Bool → Set
T true  = Unit
T false = Empty

record R : Set where
  field f : Bool
open R

record S : Set where
  field f : Bool
open S

r : R
r = record { f = false }

s : S
s = record { f = true }

bad : T (f r)
bad = unit
