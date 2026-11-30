{-# OPTIONS --erasure #-}
module ErasedMatch where

data T : Set where
  tt : T

f : @0 T → T
f tt = tt
