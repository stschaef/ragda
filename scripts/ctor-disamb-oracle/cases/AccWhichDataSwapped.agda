-- `AccWhichData`'s twin: the two files differ **only** in which alternative is
-- the correct one.  Here it is `B.c`, and `B.c` is the head of the name-sorted
-- ambiguous list where `A.c` was not — so a port that takes the head passes one
-- of this pair and fails the other.
module AccWhichDataSwapped where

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
f c = false

g : B → Bool
g c = true

-- `c`'s expected type is `B`, so the alternative must be `B.c` and `g c` must
-- reduce to `true`.
ok : T (g c)
ok = unit
