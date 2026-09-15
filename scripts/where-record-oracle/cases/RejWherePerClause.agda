-- `AccWherePerClause` with the two blocks' bodies exchanged.  `q = p` now
-- sits in the SECOND clause, where `p : T false = Empty`, so `q : Unit` must
-- not accept it.
--
-- The two files differ only in which clause holds `q = p`.  A port that gave
-- both clauses the same where-module -- one telescope, one context -- would
-- see `p : T true = Unit` in both and accept this one too.  That is the
-- failure mode the pair exists to catch, and it is invisible to a fixture
-- whose two readings are both well-typed.
module RejWherePerClause where

data Bool : Set where
  true false : Bool

data Unit : Set where
  unit : Unit

data Empty : Set where

T : Bool → Set
T true  = Unit
T false = Empty

f : (b : Bool) → T b → Unit
f true  p = q
  where
    q : Unit
    q = unit
f false p = q
  where
    q : Unit
    q = p
