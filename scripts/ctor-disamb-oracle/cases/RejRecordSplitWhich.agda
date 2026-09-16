-- `AccRecordSplitWhich` with `pick` returning the *second* component and
-- nothing else changed: `pick (mk true false)` is then `false`, `T false` is
-- `Empty`, and `unit` does not inhabit it.  Without this row,
-- `AccRecordSplitWhich`'s exit 0 would be consistent with a checker that never
-- reduced `pick` at all.
module RejRecordSplitWhich where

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
pick (mk a b) = b

bad : T (pick (mk true false))
bad = unit
