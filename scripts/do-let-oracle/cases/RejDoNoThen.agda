-- `_>>_` not in scope while a non-final `DoThen` needs it.  Upstream checks
-- the two operators separately and deliberately does NOT fall back on
-- `_>>=_` here -- see Ulf's comment in `Agda.Syntax.DoNotation`.  So a port
-- that desugared `m ; k` to `m >>= λ _ → k` would accept this file.
module RejDoNoThen where

data Tag : Set where
  a : Tag

_>>=_ : Tag → (Tag → Tag) → Tag
m >>= f = f m

test : Tag
test = do
  a
  a
