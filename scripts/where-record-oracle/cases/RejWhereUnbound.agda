-- A `where` block referring to a variable its own clause does not bind.
--
-- `n` is bound by the SECOND clause of `f`; the block hangs off the first.
-- The two clauses' blocks are two different modules with two different
-- telescopes, and nothing of the second's is in scope in the first's.
--
-- A port that built one where-module per *function* rather than one per
-- *clause*, or that took the telescope from the wrong clause, accepts this.
module RejWhereUnbound where

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

f : Nat → Nat → Nat
f zero    y = h
  where
    h : Nat
    h = n
f (suc n) y = y
