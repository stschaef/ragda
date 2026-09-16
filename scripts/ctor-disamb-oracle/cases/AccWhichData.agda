-- The target type picks the alternative.  Here the correct one is `A.c`,
-- which is *not* the head of the (name-sorted) ambiguous list.
module AccWhichData where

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

-- `c`'s expected type is `A`, so the alternative must be `A.c` and `f c` must
-- reduce to `true`.
ok : T (f c)
ok = unit
