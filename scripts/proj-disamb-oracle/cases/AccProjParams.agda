-- An overloaded projection given its record parameter explicitly:
-- `checkKnownArguments` checks `{A = Bool}` against the parameter read off
-- the principal argument's type and equates the two.  `T` makes exit 0 mean
-- `S.f` was picked and reduced.  `RejProjParamsWrong` is this file with the
-- parameter wrong.
module AccProjParams where

data Bool : Set where
  true false : Bool

data Empty : Set where

record Unit : Set where
  constructor unit

T : Bool → Set
T true  = Unit
T false = Empty

record R (A : Set) : Set where
  field f : A
open R

record S (A : Set) : Set where
  field f : A
open S

s : S Bool
s = record { f = true }

ok : T (f {A = Bool} s)
ok = unit

ok2 : T (f {Bool} s)
ok2 = unit
