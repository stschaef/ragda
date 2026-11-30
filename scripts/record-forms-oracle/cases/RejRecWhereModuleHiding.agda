-- `open Z hiding (y)` drops the pending binding of the module macro
-- (applyHiding, ConcreteToAbstract.hs:1159): y is then unassigned.
module RejRecWhereModuleHiding where

open import Agda.Builtin.Nat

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
  open Z hiding (y)
