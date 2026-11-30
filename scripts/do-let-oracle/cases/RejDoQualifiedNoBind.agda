-- `M.do` where `M` has no `_>>=_`.
--
-- `desugarDoNotation`'s `ensureInScope` looks up the QUALIFIED name, so the
-- unqualified `_>>=_` sitting at the top level -- which is perfectly usable
-- and perfectly well-typed -- must NOT satisfy it.  A port that checked the
-- unqualified name, or that fell back to it, accepts this file and then
-- silently desugars with the wrong operator.
module RejDoQualifiedNoBind where

data Tag : Set where
  outer inner : Tag

_>>=_ : Tag → (Tag → Tag) → Tag
m >>= f = outer

module M where
  irrelevant : Tag
  irrelevant = inner

test : Tag
test = M.do x ← outer
            x
