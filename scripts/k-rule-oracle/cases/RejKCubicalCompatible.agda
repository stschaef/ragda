-- --cubical-compatible sets optWithoutK by setDefault True.
{-# OPTIONS --cubical-compatible #-}
module RejKCubicalCompatible where

data _==_ {A : Set} (x : A) : A -> Set where
  refl : x == x

-- Streicher K: the index equation is `x =?= x`, a Deletion.
K : {A : Set} (P : {x : A} -> x == x -> Set)
  -> ((x : A) -> P {x} refl)
  -> {x : A} (p : x == x) -> P p
K P h refl = h _
