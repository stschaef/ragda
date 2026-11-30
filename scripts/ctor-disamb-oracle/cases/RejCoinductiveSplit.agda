-- **The headline must-fail row for the record half of `splitCon`.**
--
-- Matching on a *coinductive* record's constructor forces the value, which is
-- exactly what the guardedness checker's argument says cannot happen; upstream
-- refuses it in `checkMatchingAllowed` with `SplitOnCoinductive` before the
-- split is ever attempted.  Widening `isDataOrRecordType` to records without
-- carrying that guard across makes this file check.
module RejCoinductiveSplit where

data Bool : Set where
  true false : Bool

record Stream : Set where
  coinductive
  constructor _::_
  field
    hd : Bool
    tl : Stream

head' : Stream → Bool
head' (x :: xs) = x
