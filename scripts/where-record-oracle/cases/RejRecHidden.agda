-- `AccRecHidden` with `h = true` changed to `h = false`.  `T false` is
-- `Empty`, so `k = unit` must not fit.
--
-- Together with its neighbour this says the *named hidden* field's value
-- really did reach the telescope: if the name had been dropped and a meta
-- inserted for `h` instead, the meta would be solved from `k`'s type and both
-- files would be accepted.
module RejRecHidden where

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
r = record { h = false ; k = unit }
