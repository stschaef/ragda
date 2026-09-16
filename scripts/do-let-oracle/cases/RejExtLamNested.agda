-- The twin of `AccExtLamNested`: the same file asserting the OTHER value.
--
-- `test outer inner` takes the outer lambda's `outer` clause, then the inner
-- lambda's `inner` clause, and returns `first t s` = `inner`.  A port whose
-- inner generated definition reads the outer lambda's pattern variable where
-- the inner one's should be -- the off-by-one that two levels of nesting can
-- produce and one level cannot -- returns `outer`, which is a well-typed
-- `Tag` and therefore an ACCEPT rather than an error.
module RejExtLamNested where

open import Agda.Builtin.Equality

data Tag : Set where
  outer inner : Tag

first : Tag → Tag → Tag
first x y = x

ap : (Tag → Tag) → Tag → Tag
ap f x = f x

test : Tag → Tag → Tag
test s t = ap (λ where
                  outer → ap (λ where
                                 outer → first s t
                                 inner → first t s) t
                  inner → s) s

_ : test outer inner ≡ outer
_ = refl
