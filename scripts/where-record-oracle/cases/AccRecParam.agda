-- A record with a PARAMETER.  `_recTel def `apply` vs` is the step that turns
-- the stored field telescope into the one at these arguments; drop it and the
-- field's type is `X` from the record's own context, which is a dangling
-- index, not `Unit`.
--
-- `s2` also pins that a record expression inside a parameterised MODULE works:
-- the record's own parameters and the module's arrive by different routes
-- (`freeVarsToApply` versus the written argument) and both have to land.
--
-- Its neighbour is `RejRecParam`.
module AccRecParam where

data Bool : Set where
  true false : Bool

data Unit : Set where
  unit : Unit

record S (X : Set) : Set where
  field un : X

s1 : S Unit
s1 = record { un = unit }

module M (Y : Set) where

  record W : Set where
    field it : Y

  w : Y → W
  w y = record { it = y }

s2 : Unit → M.W Unit
s2 = M.w Unit
