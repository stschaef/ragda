-- The transport constructor is built, analysed, and found *positive*.
--
-- `RejTranspIxPos`/`AccWithKPos` pin the direction in which `plan_transp_ix`
-- must add edges.  This case pins the other direction, which is the one a
-- rebuilt approximation gets wrong: `Vec`'s index type is `Nat`, which is not in
-- the mutual block, so `transpX-Vec` contributes no edge and the family is
-- strictly positive.  A `plan_transp_ix` that over-approximated -- that took
-- the interval-exponentiated telescope `Δ^I` for something with a `Mixed`
-- occurrence, say, or that let the synthetic `Vec A (δ i0)` argument count as a
-- negative self-occurrence -- would reject this, and `agda` 2.9.0 exits 0.
{-# OPTIONS --cubical-compatible #-}
module AccTranspIxPosOk where

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

data Vec (A : Set) : Nat → Set where
  nil  : Vec A zero
  cons : (n : Nat) → A → Vec A n → Vec A (suc n)
