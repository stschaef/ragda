-- An overloaded projection *pattern* (copattern): `F` is a field of two
-- instantiations of one parameterised record, `M Bool` and `M Unit`.
-- `disambiguateProjection`'s first pass keeps the candidate whose module
-- parameters match the target `M.R Bool` (`checkParameters`, issue #1976).
-- `T` makes exit 0 mean the clause defined `M.R.F` at `Bool` with `true`.
module AccProjPatParams where

data Bool : Set where
  true false : Bool

data Empty : Set where

record Unit : Set where
  constructor unit

T : Bool → Set
T true  = Unit
T false = Empty

module M (X : Set) where
  record R : Set where
    field F : X
  open R public

module MB = M Bool
module MU = M Unit
open MB
open MU

test : M.R Bool
F test = true

ok : T (M.R.F test)
ok = unit
