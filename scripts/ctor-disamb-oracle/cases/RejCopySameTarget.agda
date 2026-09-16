-- Two module copies instantiated **identically**, so the two alternatives have
-- the same type and target the same data type: nothing can tell them apart and
-- `disambiguateByArgs` cannot either.  This is the shape in which "decide
-- anyway" is a wrong accept, and it is what the copy guard is for.
module RejCopySameTarget where

data Bool : Set where
  true false : Bool

module Param (A : Set) where
  data Box : Set where
    box : A → Box

module P1 = Param Bool
module P2 = Param Bool

open P1
open P2

bad : P1.Box
bad = box true
