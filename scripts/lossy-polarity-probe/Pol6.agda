{-# OPTIONS --lossy-unification #-}
module Pol6 where

data Bool : Set where
  true  : Bool
  false : Bool

data Box : Set where
  box : Bool -> Box

unbox : Box -> Bool
unbox (box b) = b

id2 : Bool -> Bool
id2 true  = true
id2 false = false

snd2 : Bool -> Bool -> Bool
snd2 a b = a

h : Bool -> Bool -> Bool
h x y = snd2 (id2 y) x

postulate
  P : Bool -> Set
  p : P (h true false)

q : P (h true true)
q = p
