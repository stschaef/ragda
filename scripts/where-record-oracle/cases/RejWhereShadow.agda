-- `AccWhereShadow` with the two values swapped: the outer `b` is `true`, the
-- where-bound `b` is `false`.  `T b` inside the block is therefore `Empty` and
-- `q = unit` must not fit.
--
-- A checker that let the OUTER `b` win would see `T true = Unit` and accept --
-- and would then hold a closed term at a type whose inhabitant does not
-- exist.  This is the wrong-shadowing must-fail.
--
-- Everything but the two `b` values is identical to `AccWhereShadow`, so the
-- pair rules out "rejected for some other reason".
module RejWhereShadow where

data Bool : Set where
  true false : Bool

data Unit : Set where
  unit : Unit

data Empty : Set where

T : Bool → Set
T true  = Unit
T false = Empty

b : Bool
b = true

f : Unit → Unit
f u = r
  where
    b : Bool
    b = false

    q : T b
    q = unit

    r : Unit
    r = unit
