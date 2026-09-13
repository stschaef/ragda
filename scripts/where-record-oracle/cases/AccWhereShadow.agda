-- Shadowing, made observable.  The outer `b` is `false`; the where-bound `b`
-- shadows it and is `true`.  So `T b` inside the block is `Unit` and `q =
-- unit` fits.
--
-- A checker that resolved the block's `b` to the OUTER one would compute
-- `T false = Empty` and reject.  Its neighbour `RejWhereShadow` swaps the two
-- values, so the pair pins the direction as well as the fact.
--
-- The clause's body is `r`, not `q`, so that the verdict turns on `q`'s own
-- ascription and not on the result type of `f`.
module AccWhereShadow where

data Bool : Set where
  true false : Bool

data Unit : Set where
  unit : Unit

data Empty : Set where

T : Bool → Set
T true  = Unit
T false = Empty

b : Bool
b = false

f : Unit → Unit
f u = r
  where
    b : Bool
    b = true

    q : T b
    q = unit

    r : Unit
    r = unit
