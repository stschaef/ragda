module AccPartialDoneRecordCopy where
-- (Copied from fail-reason-oracle.)  `open Monad {{...}}` copies the record
-- type; its copy reduces through its uncompiled clause, where an
-- underapplied clause does not reduce, so `checkParameters`' `reduce (Def
-- dc [])` stays a `Def` (no lambda).  Refused (86) when the copy got the
-- partially-applied-Done lambda.
-- From test/Succeed/Copatterns: `return {{stateMonad}} a` is a projection
-- copattern whose record argument is written `{{...}}`.  A projection is
-- made visible for insImp (Rules/LHS/Implicit.hs:84-86), so the
-- WrongHidingInLHS search never runs on it.

record Monad (M : Set -> Set) : Set1 where
  field
    return : {A : Set} -> A -> M A

open Monad {{...}}

record State (S A : Set) : Set where
  field runState : S -> A
open State

stateMonad : {S : Set} -> Monad (State S)
runState (return {{stateMonad}} a) s = a
