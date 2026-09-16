-- Matching on a **record** constructor in a left-hand side: `splitCon` at an
-- `IsRecord`, which `isDataOrRecordType`'s second arm is for.
--
-- The `T true = Unit; T false = Empty` shape makes the exit code depend on
-- *which field the match bound to which variable*, not merely on whether the
-- split happened: `pick (mk true false)` must reduce to `true`, which it does
-- only if `mk a b` bound `a` to the first field.  Its twin is
-- `RejRecordSplitWhich`, which differs from it only in that the projected field
-- is the other one.
module AccRecordSplitWhich where

data Bool : Set where
  true false : Bool

data Empty : Set where

record Unit : Set where
  constructor unit

T : Bool → Set
T true  = Unit
T false = Empty

record Pair : Set where
  constructor mk
  field
    one : Bool
    two : Bool

pick : Pair → Bool
pick (mk a b) = a

ok : T (pick (mk true false))
ok = unit
