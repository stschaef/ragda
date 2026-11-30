{-# OPTIONS --safe #-}
module RejDeclarePostulateSafe where
open import Agda.Builtin.Reflection
open import Agda.Builtin.Nat
open import Agda.Builtin.List
unquoteDecl p =
  declarePostulate (arg (arg-info visible (modality relevant quantity-ω)) p)
                   (def (quote Nat) [])
q : Nat
q = p
