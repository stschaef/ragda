-- No visible argument: the expected type `S → Bool` supplies the principal
-- argument's type, and the record's own field list picks `S.f`
-- (`inferOrCheckProjApp`'s first case).  Postfix `s .f` and the eta-short
-- `g = f` both go through it; `T` makes exit 0 mean `S.f` was picked.
module AccProjUnapplied where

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

s : S
s = record { f = true }

g : S → Bool
g = f

ok : T (g s)
ok = unit

ok2 : T (s .f)
ok2 = unit
