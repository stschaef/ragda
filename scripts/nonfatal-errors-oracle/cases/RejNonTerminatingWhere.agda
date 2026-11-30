module RejNonTerminatingWhere where
open import Agda.Builtin.Nat
-- The local block's warning is recorded and the outer clause is still checked.
f : Nat → Nat
f x = go x
  where
  go : Nat → Nat
  go y = go y
