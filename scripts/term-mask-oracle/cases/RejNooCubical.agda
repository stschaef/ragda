-- `RejNooNoK` under `--cubical`, which is the flag this exercise is for:
-- `--cubical` *implies* `--without-K` (`impliedPragmaOptions`), so the masks
-- have to be computed for a cubical file too, and the same closed proof of
-- `Zero` is what a missing mask buys.
--
-- This is the case that says "the cubical bucket was opened without opening a
-- hole".
{-# OPTIONS --cubical #-}
module RejNooCubical where

data Zero : Set where

mutual
  data WOne : Set where wrap : FOne -> WOne
  FOne = Zero -> WOne

data _<->_ (X : Set) : Set -> Set₁ where
  Refl : X <-> X

postulate
  iso : WOne <-> FOne

noo : (X : Set) -> (WOne <-> X) -> X -> Zero
noo .WOne Refl (wrap f) = noo FOne iso f

absurd : Zero
absurd = noo FOne iso (\ ())
