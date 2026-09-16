-- The twin of `AccLetFunTwoArgs`: the value the REVERSED argument order
-- would give.  A fold that nested the lambdas the wrong way round accepts
-- this and rejects its twin.
module RejLetFunTwoArgsSwapped where

open import Agda.Builtin.Equality

data Tag : Set where
  a b : Tag

test : Tag
test = let g : Tag → Tag → Tag
           g x y = x
       in g a b

_ : test ≡ b
_ = refl
