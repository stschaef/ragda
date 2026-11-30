-- The expected type is a function type, so `resolveAmbiguousConstructor`'s
-- `telViewPath` has to peel the `Pi`s before it can see the data type — and the
-- alternatives have to be filtered *under* that telescope.  A port that looked
-- at the unpeeled type would find `Pi`, not `Def`, and refuse.
module AccUnderPi where

data Bool : Set where
  true false : Bool

data A : Set where
  c : Bool → A

data B : Set where
  c : Bool → B

fa : Bool → A
fa = c

fb : Bool → B
fb = c
