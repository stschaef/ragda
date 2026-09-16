-- `_>>=_` shadowed by something of the WRONG TYPE.
--
-- The soundness direction for `do` notation is operator resolution, and this
-- is its sharpest shape.  A perfectly good `_>>=_` is in scope at the top
-- level; a `let` shadows it with a `Tag`, which is not a function at all.
-- Upstream resolves the operator in the scope of the block, finds the `Tag`,
-- and rejects.
--
-- A port that consulted a BUILTIN table, or that resolved `_>>=_` against the
-- top-level scope rather than the block's, finds the good one and ACCEPTS.
-- That is why the shadow here has the wrong *type* rather than the wrong
-- value: `RejDoWhichBind` catches a port that picks the wrong one of two
-- usable binds, and this row catches one that ignores an unusable shadow.
module RejDoShadowWrongType where

data Tag : Set where
  outer inner : Tag

_>>=_ : Tag → (Tag → Tag) → Tag
m >>= f = outer

test : Tag
test = let _>>=_ : Tag
           _>>=_ = inner
       in do x ← outer
             x
