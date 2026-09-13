-- A dependent record.  `p`'s type is `T b`, so the field telescope has to be
-- instantiated with the value written for `b` -- and with the value written
-- for `b`, not with the value written for some other field, nor with a meta.
--
-- The fields are also written OUT OF ORDER (`p` before `b`), so this row
-- additionally pins that `orderFields` reorders before the telescope is
-- consumed rather than after.
--
-- Its neighbour is `RejRecDependent`, which differs in one word.
module AccRecDependent where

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
r = record { b = true ; p = unit }

r′ : R
r′ = record { p = unit ; b = true }
