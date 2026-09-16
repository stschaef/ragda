{-# OPTIONS --lossy-unification #-}
module Pol8 where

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
h x true  = x
h x false = id2 false

postulate
  P : Bool -> Set
  p : P (h true true)

-- h true true = true, h true false = false, so this must reject.
q : P (h true false)
q = p
