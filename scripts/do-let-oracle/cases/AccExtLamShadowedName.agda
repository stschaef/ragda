-- An extended lambda in a context whose variables it must capture: the
-- generated definition's clauses are checked in the enclosing telescope, so
-- `k` has to reach the lambda's right-hand side at the right de Bruijn index.
-- A generated definition whose telescope was off by one still typechecks here
-- -- `k` and the lambda's own argument are both `Tag` -- so the VALUE is what
-- says which one was used.
module AccExtLamShadowedName where

open import Agda.Builtin.Equality

data Tag : Set where
  a b : Tag

test : Tag → Tag → Tag
test k = λ { a → k ; b → b }

_ : test b a ≡ b
_ = refl

_ : test a a ≡ a
_ = refl
