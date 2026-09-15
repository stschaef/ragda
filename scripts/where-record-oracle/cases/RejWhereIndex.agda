-- `AccWhereIndex` with the signature's `T b` changed to `T c`.  The
-- where-bound `h` still wants `T b`, so the application must fail.
--
-- If the where-module's telescope were off by one, `T b` inside the block
-- would BE `T c` and this file would be accepted.  That is the failure mode
-- this pair exists to catch: a wrong index usually still yields a well-typed
-- term, so a type error alone does not distinguish the two readings --
-- `T true = Unit; T false = Empty` is what makes the choice observable.
--
-- `agda` 2.9.0 reports `[UnequalTerms]`.
module RejWhereIndex where

data Bool : Set where
  true false : Bool

data Unit : Set where
  unit : Unit

data Empty : Set where

T : Bool → Set
T true  = Unit
T false = Empty

g : (b c : Bool) → T c → Unit
g b c p = h p
  where
    h : T b → Unit
    h q = unit
