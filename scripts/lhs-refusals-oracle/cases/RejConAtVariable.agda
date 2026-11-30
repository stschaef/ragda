module RejConAtVariable where

-- A constructor pattern at a type variable: SplitError.NotADatatype.

open import Agda.Builtin.Nat

f : (A : Set) → A → Nat
f A zero = 0
f A _    = 1
