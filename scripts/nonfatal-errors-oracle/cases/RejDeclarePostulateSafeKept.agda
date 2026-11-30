{-# OPTIONS --safe #-}
module RejDeclarePostulateSafeKept where
open import Agda.Builtin.Reflection
open import Agda.Builtin.Nat
open import Agda.Builtin.List
open import Agda.Builtin.Unit
-- The catchTC succeeds, so the warning stays: the handler is never run and
-- the module is rejected although no type error was raised.
unquoteDecl p =
  catchTC
    (declarePostulate (arg (arg-info visible (modality relevant quantity-ω)) p)
                      (def (quote Nat) []))
    (returnTC tt)
