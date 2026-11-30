module RejWithClauseWhereLeak where

-- A with sub-clause's where block, and the parent clause's, stay local.
open import Agda.Builtin.Nat

f : Nat → Nat
f x with x
... | y = z
  where
    z : Nat
    z = y

g : Nat
g = z
