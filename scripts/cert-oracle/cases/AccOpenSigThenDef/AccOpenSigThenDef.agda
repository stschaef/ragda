module AccOpenSigThenDef where

data D : Set
data D where
  c : D

open D

x : D
x = c
