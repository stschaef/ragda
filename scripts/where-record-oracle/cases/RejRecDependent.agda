-- `AccRecDependent` with `b = true` changed to `b = false`.  `T false` is
-- `Empty`, so `p = unit` must not fit.
--
-- This is the row that says the second field was checked against
-- `T b` INSTANTIATED WITH THE FIRST FIELD'S VALUE.  A checker that left the
-- telescope uninstantiated, or that instantiated it with a meta, accepts this
-- file and thereby holds `unit : Empty`.
--
-- `agda` 2.9.0 rejects it.
module RejRecDependent where

data Bool : Set where
  true false : Bool

data Unit : Set where
  unit : Unit

data Empty : Set where

T : Bool → Set
T true  = Unit
T false = Empty

record R : Set where
  field
    b : Bool
    p : T b

r : R
r = record { b = false ; p = unit }
