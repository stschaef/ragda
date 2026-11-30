-- The deferred field binding is checked against the field's type.
module RejRecWhereType where

open import Agda.Builtin.Nat
open import Agda.Builtin.Bool

record P : Set where
  field
    fst : Nat
    snd : Nat

p : P
p = record where
  fst = true
  snd = 1
