module RejLetNotRecursive where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

bad : Nat
bad = let y = suc y in y
