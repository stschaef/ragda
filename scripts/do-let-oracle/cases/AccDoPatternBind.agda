-- A `do` bind whose pattern is a CONSTRUCTOR, with a `where` clause for the
-- other case.  Upstream desugars this to a pattern lambda, so it is the row
-- that says the `matchingBind` half of the desugaring works -- and that the
-- clause left-hand sides were parenthesised, without which `just y` in the
-- lambda reads as two arguments rather than one applied constructor.
module AccDoPatternBind where

open import Agda.Builtin.Equality

data Tag : Set where
  a : Tag

data Maybe (A : Set) : Set where
  nothing : Maybe A
  just    : A → Maybe A

_>>=_ : {A B : Set} → Maybe A → (A → Maybe B) → Maybe B
nothing >>= _ = nothing
just x  >>= f = f x

test : Maybe Tag
test = do
  just y ← just (just a)
    where nothing → nothing
  just y

_ : test ≡ just a
_ = refl
