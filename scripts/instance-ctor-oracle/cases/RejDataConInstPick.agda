module RejDataConInstPick where

-- Twin of AccDataConInstPick: the search picks `b`, so `isA get` is
-- `false` and `w` is ill-typed.

data Bool : Set where
  true false : Bool

data Unit : Set where
  unit : Unit

data Empty : Set where

T : Bool → Set
T true  = Unit
T false = Empty

data D : Set where
  a : D
  instance
    b : D
  c : D

isA : D → Bool
isA a = true
isA _ = false

get : {{d : D}} → D
get {{d}} = d

w : T (isA get)
w = unit
