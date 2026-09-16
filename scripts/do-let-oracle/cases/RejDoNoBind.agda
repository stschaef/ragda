-- `_>>=_` not in scope.  Upstream's `ensureInScope` raises `DoNotationError`
-- rather than falling back on anything, and must: a `do` block with no bind
-- has no meaning to give it.
module RejDoNoBind where

data Tag : Set where
  a : Tag

test : Tag
test = do
  x ← a
  x
