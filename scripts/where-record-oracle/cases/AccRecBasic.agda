-- The baseline for the record half: does `record { … }` reach exit 0 at all,
-- and does `orderFields` put the fields back into the record's own order?
--
-- `r2` writes the same two fields the other way round.  A checker that did not
-- reorder would check `g`'s expression against `f`'s type; here both are `A`
-- so it would still pass, which is why `AccRecDependent` exists as well.
module AccRecBasic where

postulate A : Set
postulate a : A

record R : Set where
  field
    f : A
    g : A

r1 : R
r1 = record { f = a ; g = a }

r2 : R
r2 = record { g = a ; f = a }

-- A record with no fields at all: `record {}` is its unique value.
record Top : Set where

t : Top
t = record { }
