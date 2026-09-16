-- A QUALIFIED `do` block, `M.do`.  Upstream's `desugarDoNotation` takes the
-- qualifier and scopes BOTH operators to it (`M._>>=_`, `M._>>_`), and
-- `qualifiedExpression` then wraps the desugared expression in `A.Qualified`
-- so the qualifier still has a range to highlight.  This port refused the
-- qualified case outright until the `A.Qualified` wrapper was wired up; the
-- desugaring underneath had been right all along.
--
-- The discriminating part is the `let`-bound `_>>=_`, which yields `outer`
-- and would win if the qualifier were ignored, exactly as it does in
-- `AccDoWhichBind`.  `M._>>=_` yields `inner`, and both readings are
-- well-typed, so only the value says which operator the block resolved.
--
-- The shadowing bind has to be a `let`: redefining `_>>=_` inside `module M`
-- while a top-level one is in scope is `[ClashingDefinition]` under `agda`
-- 2.9.0 (measured), which would make this row a rejection for a reason that
-- has nothing to do with the qualifier.
module AccDoQualified where

open import Agda.Builtin.Equality

data Tag : Set where
  outer inner : Tag

module M where
  _>>=_ : Tag → (Tag → Tag) → Tag
  m >>= f = inner

test : Tag
test = let _>>=_ : Tag → (Tag → Tag) → Tag
           _>>=_ m f = outer
       in M.do x ← outer
               x

_ : test ≡ inner
_ = refl
