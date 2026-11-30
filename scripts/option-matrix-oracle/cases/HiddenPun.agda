module HiddenPun where

data N : Set where
  z : N
  s : N → N

f : {x : N} → N
f {x} = x
