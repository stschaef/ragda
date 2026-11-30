-- The `--without-K` masking case, issue #1023, by Jesper Cockx and Conor
-- McBride.  This is `~/agda/test/Fail/Issue1023.agda` except for the module
-- header and the flag: upstream writes `--cubical-compatible`, which is still
-- SC-gated in this port for an unrelated reason (`Rules/Data.hs`s
-- `defineTranspIx`), so the case uses the `--without-K` it implies.  It is the
-- whole reason `argumentMasksForPath` exists.
--
-- `RejNooCubical` keeps the cubical flag; between them the two cover both
-- routes to the masks.
--
-- `noo`'s third argument has type `X`, a *variable*.  That is not a data or
-- record type, so `--without-K` masks it.  With the mask, `wrap f` gives no
-- structural descent and `noo` is rejected.  WITHOUT the mask, `f` looks like
-- a proper subterm of `wrap f`, `noo` passes termination, and `absurd : Zero`
-- below is a closed proof of the empty type.
--
-- A wrong mask here is therefore not an over-approximation, it is a proof of
-- the empty type.
{-# OPTIONS --without-K #-}
module RejNooNoK where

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
