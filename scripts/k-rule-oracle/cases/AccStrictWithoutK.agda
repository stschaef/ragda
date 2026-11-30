-- `eSplitOnStrict`: splitting on a value of a strict (SSet) data type turns
-- K back on for the unifier (Rules/LHS.hs:1398, "if the data type we split
-- on is a strict set, we locally enable --with-K during unification").  So K
-- for a strict equality checks under --without-K.
{-# OPTIONS --without-K --two-level #-}
module AccStrictWithoutK where

open import Agda.Primitive

data _==_ {A : Set} (x : A) : A -> SSet where
  refl : x == x

K : {A : Set} {x : A} (P : x == x -> SSet) -> P refl -> (p : x == x) -> P p
K P h refl = h
