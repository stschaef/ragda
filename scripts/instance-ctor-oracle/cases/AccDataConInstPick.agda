module AccDataConInstPick where

-- A data constructor declared `instance` (Rules/Data.hs:348-358) is a
-- candidate, and it is the one chosen: `get` reduces to `b`.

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

isB : D → Bool
isB b = true
isB _ = false

get : {{d : D}} → D
get {{d}} = d

w : T (isB get)
w = unit
