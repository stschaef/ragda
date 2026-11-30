-- Two records with a field of the same name and the same type.  `f s`
-- is disambiguated by the principal argument's type (`S`), and the
-- `T true = Unit` trick makes exit 0 mean "`S.f` was picked and `f s`
-- reduced to `true`".  `RejProjWhich` is this file with `ok`'s argument
-- swapped to `r`, whose field is `false`.
module AccProjWhich where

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

ok : T (f s)
ok = unit
