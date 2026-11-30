-- `~/agda/test/Fail/Issue1023-MaskNonData.agda`: the same unsoundness routed
-- through a `where`-bound helper, so the offending call crosses from one
-- member of the mutual block to another rather than being a self-call.  A
-- port that computed the masks once per *mutual block* rather than once per
-- `(name, projection-path)` pair would get one of these two right and the
-- other wrong.
{-# OPTIONS --cubical-compatible #-}
module RejNooLocal where

data Zero : Set where

mutual
  data WOne : Set where wrap : FOne -> WOne
  FOne = Zero -> WOne

data _<->_ (X : Set) : Set -> Set₁ where
  Refl : X <-> X

postulate
  iso : WOne <-> FOne

auoo : WOne -> Zero
auoo (wrap f) = noo FOne iso f
  where
    noo : (X : Set) -> (WOne <-> X) -> X -> Zero
    noo .WOne Refl w = auoo w

absurd : Zero
absurd = auoo (wrap \ ())
