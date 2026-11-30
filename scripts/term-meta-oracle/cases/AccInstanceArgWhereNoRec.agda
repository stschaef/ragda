{-# OPTIONS --allow-unsolved-metas #-}
-- As AccInstanceArgNoRec, with the open meta in a where function that no
-- member names: the source names `aux` only, and `aux` has no open meta, so
-- the block is acyclic whatever agda solved.
module AccInstanceArgWhereNoRec where
open import Agda.Builtin.Nat
postulate
  C : Set
  instance cI : {n : Nat} → C
use : ⦃ C ⦄ → Nat
use = 0
test : Nat → Nat
test n = aux
  where
  aux : Nat
  aux = 0
  other : Nat
  other = use
