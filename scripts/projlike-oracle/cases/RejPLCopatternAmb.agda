module RejPLCopatternAmb where
open import Agda.Builtin.Bool

data Empty : Set where
record Unit : Set where
T : Bool → Set
T true  = Unit
T false = Empty

-- `S._.f` (the re-export of R's field through `open R r public` in the
-- parameterised record S) is projection-like.  As a candidate of the
-- ambiguous copattern `.f` below it is `wrongProj` (Rules/LHS.hs:1833), so
-- R.f is chosen.
record R : Set where
  field f : Bool

record S (b : Bool) : Set where
  field r : R
  open R r public

open R
open S

x : R
x .f = false

ok : T (x .f)
ok = _
