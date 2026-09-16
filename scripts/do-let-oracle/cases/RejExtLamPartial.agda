-- The coverage must-fail for extended lambdas.
--
-- An extended lambda becomes a generated definition with its own clauses, so
-- it acquires a COVERAGE obligation like any other definition.  This one does
-- not cover `b`.  A port that generated the definition but routed it around
-- the coverage post-pass accepts this file, and a partial function would then
-- be usable as a total one.
module RejExtLamPartial where

data Tag : Set where
  a b : Tag

test : Tag → Tag
test = λ { a → b }
