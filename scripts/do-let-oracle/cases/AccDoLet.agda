-- A `let` statement inside a `do` block: `DoLet`, which desugars to an
-- ordinary `let ... in` around the rest of the block.
module AccDoLet where

open import Agda.Builtin.Equality

data Tag : Set where
  a b : Tag

_>>=_ : Tag → (Tag → Tag) → Tag
m >>= f = f m

test : Tag
test = do
  x ← a
  let z = x
  z

_ : test ≡ a
_ = refl
