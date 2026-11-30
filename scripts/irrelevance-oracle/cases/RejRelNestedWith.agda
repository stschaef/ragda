-- The twin: a nested `with` in a relevant definition may not use an
-- irrelevant definition.
module RejRelNestedWith where

open import Agda.Builtin.Nat
open import Agda.Builtin.Bool

postulate
  .a : Nat

w : Bool → Bool → Nat
w x y with x
... | true with y
...   | true = a
...   | false = zero
w x y | false = zero
