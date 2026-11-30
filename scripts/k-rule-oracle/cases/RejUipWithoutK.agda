{-# OPTIONS --without-K #-}
module RejUipWithoutK where

data _==_ {A : Set} (x : A) : A -> Set where
  refl : x == x

-- UIP: after the first split, `q : x == x`, a second Deletion.
uip : {A : Set} {x y : A} (p q : x == y) -> p == q
uip refl refl = refl
