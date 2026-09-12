module AccOpenAfter where

data D : Set where
  c : D

open D

x : D
x = c
