-- The shape the brief names by hand: a recursive call under a *path* type
-- whose argument is not structurally smaller.
--
-- `step`'s second argument has type `P i`, where `P : I → Set` is a
-- *function*, so its head is a `Def` for a `Function{}` — neither `Datatype`
-- nor `Record` — and `--without-K` (implied by `--cubical`) masks it.  With
-- the mask, `c y` gives no descent.  Neither does the first argument: `i` is
-- an interval variable and `I` is a primitive, so it is masked too.
--
-- Unmask either one and the loop is accepted: `y` is a proper subterm of
-- `c (c y)`.  The ways to get that wrong are exactly the ways to get
-- `isDataOrRecord` wrong — reducing `P i` when upstream does not, or following
-- a `Function` to the `data` it happens to return.
{-# OPTIONS --cubical #-}
module RejPathArgCubical where

open import Agda.Primitive.Cubical

data D : Set where
  c : D → D

P : I → Set
P _ = D

step : (i : I) → P i → D
step i (c y) = step i (c (c y))
