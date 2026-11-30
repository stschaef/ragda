{-# OPTIONS --allow-unsolved-metas #-}
-- The instance `cI {_n}` leaves `_n` open and unconstrained, behind a solved
-- instance meta.  No member is named in the source, so no solution agda can
-- give `_n` makes `test` recursive.
module AccInstanceArgNoRec where
open import Agda.Builtin.Nat
postulate
  C : Set
  instance cI : {n : Nat} → C
use : ⦃ C ⦄ → Nat
use = 0
test : Nat → Nat
test n = use
