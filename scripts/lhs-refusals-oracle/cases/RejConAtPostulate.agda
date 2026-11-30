module RejConAtPostulate where

-- A constructor pattern at a postulated type: SplitError.NotADatatype.

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

postulate
  A : Set

f : A → Nat
f zero = 0
