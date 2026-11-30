{-# OPTIONS --allow-unsolved-metas #-}
-- A with-function in the block (a generated member) and a real loop.
module RejInstanceArgWithLoop where
open import Agda.Builtin.Nat
postulate
  C : Set
  instance cI : {n : Nat} → C
use : ⦃ C ⦄ → Nat
use = 0
test : Nat → Nat
test n with use
... | k = test (k + n)
