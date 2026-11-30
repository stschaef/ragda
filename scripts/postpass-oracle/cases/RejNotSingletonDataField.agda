module RejNotSingletonDataField where

data Bool : Set where
  true false : Bool

record R : Set where
  field
    b : Bool

r : R
r = _
