module RejSplitOnUnchecked where

record R : Set

f : R → Set
f record{} = R

record R where
