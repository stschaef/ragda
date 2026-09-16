-- `AccCopyByArgs` with the arguments written as constructor applications
-- instead of as named definitions, and nothing else changed.
--
-- `disambiguateByArgs`'s `visibleVarArgs` returns `Nothing` for anything that is
-- not an `A.Var` or an `A.Def`, so the argument skeleton is `[Nothing]`, `match`
-- succeeds against both candidates, and `agda` 2.9.0 reports
-- `CantResolveOverloadedConstructorsTargetingSameDatatype`.  The row is the
-- evidence that stage 3 is a *narrow* heuristic and not "try both and see which
-- typechecks": a port that implemented it as the latter would accept this file,
-- which is a wrong accept, and would pick `P1.box` for a program `agda` refuses
-- to give a meaning to at all.
module RejCopyAmbigArgs where

data Bool : Set where
  true false : Bool

data Nat : Set where
  zero : Nat

module Param (A : Set) where
  data Box : Set where
    box : A → Box

module P1 = Param Bool
module P2 = Param Nat

open P1
open P2

bad : P1.Box
bad = box true
