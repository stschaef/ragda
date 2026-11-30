{-# OPTIONS --lossy-unification #-}
module Pol3 where

data Bool : Set where
  true  : Bool
  false : Bool

id2 : Bool -> Bool
id2 true  = true
id2 false = false

snd2 : Bool -> Bool -> Bool
snd2 a b = a

h : Bool -> Bool -> Bool
h true  y = y
h false y = true

postulate
  P : Bool -> Set
  p : P (h true false)

-- `P (h true false) =?= P (h true true)`.  The second argument of `h` really
-- does determine the result when the first is `true`, so both binaries must
-- REJECT.  An accept means the first-order approximation skipped that
-- argument, i.e. the polarity analysis called it Nonvariant when upstream's
-- getPolarity' does not.
q : P (h true true)
q = p
