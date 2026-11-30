module RejCopiedFieldWrongType where

open import Agda.Builtin.Nat

record Box (A : Set) : Set where
  field unbox : A

open Box (record { unbox = 3 })

-- The copied field has type Nat, not Set.
x : Set
x = unbox
