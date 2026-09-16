-- A `let`-bound function with an ARGUMENT and no type signature.  The
-- nicifier leaves this uncategorised, exactly as it leaves a pattern `let`,
-- and the two are told apart by whether the left-hand side parses as a
-- pattern: `f x` with `f` not a constructor does not, so this takes the
-- prefix-left-hand-side route and `f` is bound to a lambda.
module AccLetFunArgs where

open import Agda.Builtin.Equality

data Tag : Set where
  a b : Tag

swap : Tag → Tag
swap a = b
swap b = a

test : Tag
test = let f x = swap x in f a

_ : test ≡ b
_ = refl
