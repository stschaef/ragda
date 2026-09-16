-- An extended lambda INSIDE an extended lambda.
--
-- The inner lambda's generated definition is created in a context that
-- already contains the outer lambda's pattern variable, on top of `test`'s
-- own two.  So the telescope `checkFunDefS` abstracts over and the spine
-- `getContextArgs` supplies have to agree at two levels of nesting, not one,
-- and the inner definition has to be filed under the SAME mutual block as the
-- outer one (`add_definition` reads the ambient block, which the outer
-- lambda's check has not changed).
--
-- `first x y = x` is again the discriminator: `test outer inner` reaches the
-- inner lambda's `inner` clause and returns `first t s`, which is `inner`.
-- A port that mixed up the two levels' variables returns `outer`, which is a
-- well-typed `Tag`.  Its twin `RejExtLamNested` asserts that value.
module AccExtLamNested where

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

_ : test outer inner ≡ inner
_ = refl

_ : test outer outer ≡ outer
_ = refl
