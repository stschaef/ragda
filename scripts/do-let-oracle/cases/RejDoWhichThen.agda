-- The wrong-accept twin of `AccDoWhichThen`.
module RejDoWhichThen where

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

_ : test ≡ outer
_ = refl
