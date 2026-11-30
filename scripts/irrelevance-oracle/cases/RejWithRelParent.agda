-- The twin: a relevant parent's with-clauses may not use an irrelevant
-- definition.
module RejWithRelParent where

open import Agda.Builtin.Nat
open import Agda.Builtin.Bool

postulate
  .a : Nat

w : Bool → Nat
w x with x
... | true = a
... | false = zero
