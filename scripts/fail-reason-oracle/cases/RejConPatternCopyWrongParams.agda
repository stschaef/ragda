module RejConPatternCopyWrongParams where
-- tag: UnequalTerms
-- Issue1975: the only `c` in scope is the copy from `open M true`, whose data
-- type fixes `b = true`; matching it at `M.D false` would prove `T false`.
-- checkConstructorParameters (Rules/LHS.hs:2054) compares `true` with
-- `false`.

data Empty : Set where

record Unit : Set where

data Bool : Set where
  true false : Bool

T : Bool -> Set
T false = Empty
T true  = Unit

module M (b : Bool) where
  data D : Set where
    c : T b -> D

open M true

test : M.D false -> Empty
test (c x) = x
