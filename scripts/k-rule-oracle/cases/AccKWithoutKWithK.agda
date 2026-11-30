-- The later flag wins.
{-# OPTIONS --without-K --with-K #-}
module AccKWithoutKWithK where

data _==_ {A : Set} (x : A) : A -> Set where
  refl : x == x

-- Streicher K: the index equation is `x =?= x`, a Deletion.
K : {A : Set} (P : {x : A} -> x == x -> Set)
  -> ((x : A) -> P {x} refl)
  -> {x : A} (p : x == x) -> P p
K P h refl = h _

-- UIP: after the first split, `q : x == x`, a second Deletion.
uip : {A : Set} {x y : A} (p q : x == y) -> p == q
uip refl refl = refl
