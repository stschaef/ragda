{-# OPTIONS --cubical #-}
module CubicalMatch where

data T : Set where
  tt : T

f : T → T
f tt = tt
