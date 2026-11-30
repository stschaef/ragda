-- **Must-fail row.**  `AccProjParams` with the explicit parameter wrong:
-- `s : S Bool`, but the parameter says `Unit`.  `checkKnownArguments`'s
-- `equalTerm a u v` is what rejects it (`[UnequalTerms]`, as
-- `Fail/Issue1944-checkParams2`); a port that only *checked* the parameter
-- and skipped the equation would accept it.
module RejProjParamsWrong where

data Bool : Set where
  true false : Bool

record Unit : Set where
  constructor unit

record R (A : Set) : Set where
  field f : A
open R

record S (A : Set) : Set where
  field f : A
open S

s : S Bool
s = record { f = true }

bad : Bool
bad = f {A = Unit} s
