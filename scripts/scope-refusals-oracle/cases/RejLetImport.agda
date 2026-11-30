module RejLetImport where
open import Agda.Builtin.Nat
f : Nat
f = let open import Agda.Builtin.Bool in 1
