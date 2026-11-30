-- `x ← m` where `x` is a plain variable desugars to a PLAIN lambda, but
-- `only ← m` where `only` is a constructor desugars to a pattern lambda --
-- and which it is is a *scope* question, decided by looking the name up.
-- This file binds a name that is a constructor, so the pattern-lambda route
-- must be taken even though the pattern is a single name with no `where`.
module AccDoSingleNameIsNotAPattern where

open import Agda.Builtin.Equality

data One : Set where
  only : One

data Tag : Set where
  a : Tag

_>>=_ : One → (One → Tag) → Tag
only >>= f = f only

test : Tag
test = do
  only ← only
  a

_ : test ≡ a
_ = refl
