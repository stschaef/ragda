-- The twin of `AccExtLamUnderParams`: the same file asserting the OTHER
-- value.
--
-- `Sec.test inner outer outer` is `first u q` with `u = inner` and
-- `q = outer`, i.e. `inner`.  A port whose generated auxiliary definition
-- reads the section parameter at the pattern variable's index -- an off-by-
-- |Sec| error in `getContextArgs` against the telescope `checkFunDefS`
-- abstracts over -- computes `outer`, which is a well-typed `Tag` and
-- therefore an ACCEPT rather than an error.  That is the wrong accept this
-- row exists to catch.
module RejExtLamUnderParams where

open import Agda.Builtin.Equality

data Tag : Set where
  outer inner : Tag

first : Tag → Tag → Tag
first x y = x

ap : (Tag → Tag) → Tag → Tag
ap f x = f x

module Sec (u : Tag) where
  test : Tag → Tag → Tag
  test t q = ap (λ where
                    outer → first u q
                    inner → first q u) t

_ : Sec.test inner outer outer ≡ outer
_ = refl
