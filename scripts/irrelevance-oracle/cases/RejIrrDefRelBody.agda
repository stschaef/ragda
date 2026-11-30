-- A relevant definition's body may not use an irrelevant definition: the
-- judgement is only made irrelevant for an irrelevant definition.
module RejIrrDefRelBody where

open import Agda.Builtin.Nat

postulate
  .a : Nat

b : Nat
b = suc a
