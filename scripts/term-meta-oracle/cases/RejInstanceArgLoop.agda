{-# OPTIONS --allow-unsolved-metas #-}
-- An open instance argument beside a real non-descending call.
module RejInstanceArgLoop where
open import Agda.Builtin.Nat
postulate
  C : Set
  instance cI : {n : Nat} → C
use : ⦃ C ⦄ → Nat
use = 0
test : Nat → Nat
test n = use + test n
