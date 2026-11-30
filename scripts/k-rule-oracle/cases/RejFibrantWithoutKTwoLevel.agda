-- AccStrictWithoutK's control: the same file at a fibrant (Set) equality.
-- `--two-level` alone does not turn K on; only the strict *sort* of the type
-- being split does.
{-# OPTIONS --without-K --two-level #-}
module RejFibrantWithoutKTwoLevel where

data _==_ {A : Set} (x : A) : A -> Set where
  refl : x == x

K : {A : Set} {x : A} (P : x == x -> Set) -> P refl -> (p : x == x) -> P p
K P h refl = h
