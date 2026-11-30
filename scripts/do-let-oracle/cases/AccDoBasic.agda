-- A `do` block at all: the baseline.  Read every `Rej*` row with this one or
-- not at all, because a port that refuses every `do` block passes them all.
module AccDoBasic where

open import Agda.Builtin.Equality

data Tag : Set where
  a b : Tag

_>>=_ : Tag → (Tag → Tag) → Tag
m >>= f = f m

_>>_ : Tag → Tag → Tag
m >> n = n

test : Tag
test = do
  x ← a
  b
  x

_ : test ≡ a
_ = refl
