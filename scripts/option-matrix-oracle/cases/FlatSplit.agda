{-# OPTIONS --cohesion #-}
module FlatSplit where

data T : Set where
  a b : T

f : @♭ T → T
f a = b
f b = a
