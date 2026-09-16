-- The twin of `AccDoQualified`: the same file asserting the OTHER value.
--
-- `M.do` must resolve `M._>>=_` (which yields `inner`), not the `let`-bound
-- `_>>=_` that shadows the unqualified name (which yields `outer`).  Both
-- readings are well-typed, so a port that drops the qualifier does not fail
-- here -- it ACCEPTS this file.  That is the wrong accept this row exists to
-- catch, and it is the operator-resolution soundness direction: a bad
-- desugaring is normally just a type error, but a bad *choice of operator* is
-- a silent change of meaning that typechecks either way.
module RejDoQualified where

open import Agda.Builtin.Equality

data Tag : Set where
  outer inner : Tag

module M where
  _>>=_ : Tag → (Tag → Tag) → Tag
  m >>= f = inner

test : Tag
test = let _>>=_ : Tag → (Tag → Tag) → Tag
           _>>=_ m f = outer
       in M.do x ← outer
               x

_ : test ≡ outer
_ = refl
