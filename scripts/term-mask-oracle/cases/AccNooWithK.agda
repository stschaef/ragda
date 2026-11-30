-- The `--with-K` half of the pair.  Byte for byte `RejNooNoK` with the
-- dialect flag flipped: with K nothing is masked, `f` *is* a subterm of
-- `wrap f`, and Agda accepts.  (With K the inconsistency lives in the
-- postulate `iso`, not in the termination checker, which is why upstream
-- accepts this file and rejects the other.)
--
-- The pair is the test.  A port that masks unconditionally passes `RejNooNoK`
-- and fails here; a port that never masks does the reverse.  Only actually
-- reading the option gets both, which is the whole content of
-- `TerminationPolicy::without_k` having a writer as well as a reader.
{-# OPTIONS --with-K #-}
module AccNooWithK where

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
