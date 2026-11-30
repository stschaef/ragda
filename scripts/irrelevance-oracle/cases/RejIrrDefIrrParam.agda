-- Without --irrelevant-projections an irrelevant definition's body does NOT
-- get a divided context (applyRelevanceToContextFunBody): an irrelevant
-- module parameter stays unusable in it.
module RejIrrDefIrrParam where

open import Agda.Builtin.Nat

module _ .(n : Nat) where
  .b : Nat
  b = n
