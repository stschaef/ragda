-- The last statement of a `do` block must be an expression or an absurd
-- match.  A trailing bind has nothing to bind into.
module RejDoLastStmt where

data Tag : Set where
  a : Tag

_>>=_ : Tag → (Tag → Tag) → Tag
m >>= f = f m

test : Tag
test = do
  x ← a
