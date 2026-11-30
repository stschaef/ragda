module RejNotSingletonDeep where

data Bool : Set where
  true false : Bool

record Unit : Set where

record Inner : Set where
  field
    u : Unit
    b : Unit → Bool

record Outer : Set where
  field
    i : Inner

o : Outer
o = _
