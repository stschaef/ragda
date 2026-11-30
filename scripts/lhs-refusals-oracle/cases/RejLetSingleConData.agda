module RejLetSingleConData where

-- Even a data type with a single constructor is not a record: ShouldBeRecordPattern.

open import Agda.Builtin.Nat

data Box : Set where
  box : Nat → Box

unbox : Box → Nat
unbox b = let (box n) = b in n
