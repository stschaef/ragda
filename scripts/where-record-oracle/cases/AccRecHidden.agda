-- A hidden field, GIVEN by name.  Agda issue #2494: `insertMissingFields`
-- has to put the field's name on as the *argument* name, or implicit
-- insertion cannot tell which hidden field is being named, silently inserts a
-- meta for it, and then complains about the expression that was meant for it.
--
-- The `T` discriminator makes the choice observable: `h`'s value decides
-- `k`'s type, so if `h = true` were dropped and a meta inserted instead, `k =
-- unit` would have nothing to check against.
module AccRecHidden where

data Bool : Set where
  true false : Bool

data Unit : Set where
  unit : Unit

data Empty : Set where

T : Bool → Set
T true  = Unit
T false = Empty

record H : Set where
  field
    {h} : Bool
    k   : T h

r : H
r = record { h = true ; k = unit }
