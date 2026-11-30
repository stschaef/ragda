-- The same question for `_>>_`, which upstream resolves separately from
-- `_>>=_` and only when a non-final `DoThen` statement is present.  The last
-- statement of a block is the body, not a use of `_>>_`, which is why the
-- block below has two statements and not one.
module AccDoWhichThen where

open import Agda.Builtin.Equality

data Tag : Set where
  outer inner : Tag

_>>_ : Tag → Tag → Tag
m >> n = outer

test : Tag
test = let _>>_ : Tag → Tag → Tag
           _>>_ m n = inner
       in do outer
             outer

_ : test ≡ inner
_ = refl
