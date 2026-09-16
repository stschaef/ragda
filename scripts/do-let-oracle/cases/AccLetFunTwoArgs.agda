-- Two arguments, so the fold that builds the lambdas has to nest them in the
-- right ORDER.  `g x y = x` applied to `a b` is `a` in order and `b`
-- reversed; both readings are well-typed, so only the value tells them apart.
--
-- This one carries a type signature, so it is the `FunSig`/`FunDef` pair arm
-- that handles it rather than the uncategorised-clause arm `AccLetFunArgs`
-- exercises -- and both routes end in the same lambda fold.  The signature is
-- not optional here: without it `agda` 2.9.0 itself reports
-- `[UnsolvedConstraints]`, because nothing constrains `y`'s type.
module AccLetFunTwoArgs where

open import Agda.Builtin.Equality

data Tag : Set where
  a b : Tag

test : Tag
test = let g : Tag → Tag → Tag
           g x y = x
       in g a b

_ : test ≡ a
_ = refl
