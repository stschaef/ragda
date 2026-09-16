-- The rejecting half of the which-clause pair; see `AccExtLamWhichClause`
-- for what the pair is for.  Identical to it but for the asserted
-- application.
--
-- `pick true` is `false`, so `T (pick true)` is `Empty` and `unit` does not
-- check.  A port that selected the second clause for EVERY argument -- or
-- reduced `pick` to its last clause's body, or generated one clause instead
-- of two -- makes this `T true`, which is inhabited, and accepts the file.
module RejExtLamWhichClause where

data Bool : Set where
  true false : Bool

data Unit : Set where
  unit : Unit

data Empty : Set where

T : Bool → Set
T true  = Unit
T false = Empty

pick : Bool → Bool
pick = λ { true → false ; false → true }

-- `T (pick true)` is `Empty` if the FIRST clause was selected.
_ : T (pick true)
_ = unit
