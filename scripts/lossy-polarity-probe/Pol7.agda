{-# OPTIONS --lossy-unification #-}
module Pol7 where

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
h x y = unbox (box y)

postulate
  P : Bool -> Set
  p : P (h true false)

q : P (h true true)
q = p
