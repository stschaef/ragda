-- RejPropSplitIntoSet with the target in Prop: allowed.
{-# OPTIONS --prop #-}
module AccPropSplitIntoProp where

data P : Prop where
  a b : P

g : P → P
g a = b
g b = a

data Q : Prop where
  q : P → Q

h : Q → P
h (q x) = g x
