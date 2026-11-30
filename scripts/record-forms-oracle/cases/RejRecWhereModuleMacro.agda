-- AccRecWhereModuleMacro with the renaming's value checked against the
-- other field: a directive resolved to the wrong name swaps them.
module RejRecWhereModuleMacro where

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

record X : Set where
  field
    x : Nat
    y : Nat

module Y (n : Nat) where
  a : Nat
  a = n
  y : Nat
  y = suc n

q : X
q = record where
  module Z = Y 7 renaming (a to x) using (y)
  open Z

_ : q ≡ record { x = 8 ; y = 7 }
_ = refl
