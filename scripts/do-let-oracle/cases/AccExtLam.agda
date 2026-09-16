-- An extended lambda at all.  The scope checker already turns this into a
-- generated private definition with the lambda's clauses; what this row asks
-- is whether the TYPE CHECKER then checks that definition.
module AccExtLam where

open import Agda.Builtin.Equality

data Tag : Set where
  a b : Tag

test : Tag → Tag
test = λ { a → b ; b → a }

_ : test a ≡ b
_ = refl
