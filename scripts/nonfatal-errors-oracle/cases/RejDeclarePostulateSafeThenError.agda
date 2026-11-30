{-# OPTIONS --safe #-}
module RejDeclarePostulateSafeThenError where
open import Agda.Builtin.Reflection
open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
open import Agda.Builtin.List
unquoteDecl p =
  declarePostulate (arg (arg-info visible (modality relevant quantity-ω)) p)
                   (def (quote Nat) [])
-- A hard error in a later declaration: the warning is printed first.
q : Bool
q = p
