-- Two clauses, each with a `where` block, and both blocks define a name
-- spelled `q`.  They are two DIFFERENT modules with two different telescopes,
-- and each `q` may only see its own clause's pattern variables.
--
-- The `T` discriminator makes the difference in the *types*: after `f true p`
-- the variable `p` has type `T true = Unit`, and after `f false p` it has type
-- `T false = Empty`.  Here it is the FIRST clause that uses `p`, where `Unit`
-- is what `q` wants.
--
-- Its neighbour `RejWherePerClause` moves the use to the second clause, where
-- the same text must fail.  A port that keyed where-modules by *function*
-- rather than by *clause*, or that reused the first clause's telescope for the
-- second, accepts both.
--
-- (The more obvious shadowing fixture -- a `where`-bound name shadowing a
-- top-level one -- cannot be written: `agda` 2.9.0 rejects it as
-- `[ClashingDefinition]`, so it tests the scope checker and not this path.)
module AccWherePerClause where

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
    q = p
f false p = q
  where
    q : Unit
    q = unit
