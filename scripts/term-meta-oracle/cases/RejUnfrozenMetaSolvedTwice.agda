{-# OPTIONS --allow-unsolved-metas #-}
-- agda solves `_x := 1` from p (same declaration, so not yet frozen) and
-- then rejects q (1 ≠ 2).  A port that leaves `_x` open carries the
-- constraints on, which must not be an accept.
module RejUnfrozenMetaSolvedTwice where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
mutual
  x : Nat
  x = _
  p : x ≡ 1
  p = refl
  q : x ≡ 2
  q = refl
