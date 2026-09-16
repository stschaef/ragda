-- The twin of `AccDoWhichBind`: the same program asserting the value the
-- *outer*, shadowed `_>>=_` would have produced.
--
-- This is the wrong-accept row for `do` notation.  If this file is accepted,
-- the port resolved `_>>=_` somewhere other than the scope of the `do` block
-- -- against the top level, or against a builtin table -- and every `do`
-- block in a development with a local bind means something other than what
-- it says, while still typechecking.
module RejDoWhichBind where

open import Agda.Builtin.Equality

data Tag : Set where
  outer inner : Tag

_>>=_ : Tag → (Tag → Tag) → Tag
m >>= f = outer

test : Tag
test = let _>>=_ : Tag → (Tag → Tag) → Tag
           _>>=_ m f = inner
       in do x ← outer
             x

_ : test ≡ outer
_ = refl
