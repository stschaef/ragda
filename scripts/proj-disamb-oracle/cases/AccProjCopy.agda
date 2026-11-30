-- Issue #1973's shape: one candidate is a projection of a *module copy* of a
-- parameterised record.  `getDefType` has to use the original projection
-- (`origProjection`) to instantiate the parameters read off the reduced
-- principal type.  `T` makes exit 0 mean the copy's field was picked and
-- reduced: `M.R.f` of `mk true` is `true`.
module AccProjCopy where

data Bool : Set where
  true false : Bool

data Empty : Set where

record Unit : Set where
  constructor unit

T : Bool → Set
T true  = Unit
T false = Empty

module M (X : Set₁) where
  record R (A : Set) : Set where
    constructor mk
    field f : A
  open R public

open M Set

record S : Set where
  field f : Bool
open S

x : R Bool
x = mk true

ok : T (f x)
ok = unit
