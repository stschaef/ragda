-- Coverage sees through a record pattern: the false case is missing.
module RejRecPatMissingClause where

open import Agda.Builtin.Bool

record R : Set where
  constructor mk
  field
    b : Bool
    c : Bool

f : R → Bool
f record { b = true } = true
