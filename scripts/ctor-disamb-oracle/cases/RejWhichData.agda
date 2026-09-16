-- `AccWhichData` with the *value* flipped and nothing else: `g c` reduces to
-- `false`, so `T (g c)` is `Empty` and `unit` does not inhabit it.  The row
-- exists so that `AccWhichData`'s exit 0 means "`T (f c)` reduced to `Unit`"
-- and not "`T _` was never reduced at all".
module RejWhichData where

data Bool : Set where
  true false : Bool

data Empty : Set where

record Unit : Set where
  constructor unit

T : Bool → Set
T true  = Unit
T false = Empty

data A : Set where
  c : A

data B : Set where
  c : B

f : A → Bool
f c = true

g : B → Bool
g c = false

bad : T (g c)
bad = unit
