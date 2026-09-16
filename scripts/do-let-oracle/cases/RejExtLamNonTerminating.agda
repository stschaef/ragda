-- The termination must-fail for extended lambdas.
--
-- The generated definition also acquires a TERMINATION obligation.  This one
-- recurses on itself with no descent.  A port that generated the definition
-- but did not submit it to the termination checker accepts this file, and
-- `loop a` then inhabits `Empty`.
module RejExtLamNonTerminating where

data Empty : Set where

data Tag : Set where
  a : Tag

loop : Tag → Empty
loop = λ { n → loop n }
