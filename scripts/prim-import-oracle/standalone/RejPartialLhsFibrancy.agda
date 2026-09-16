-- `~/agda/test/Fail/Issue8440`: matching on a fibrant constructor under a
-- `Partial` whose `IsOne` context type is not fibrant.  `[SortOfSplitVarError]`
-- through `checkIsCoFibrant`, and the third reason `Agda.Primitive.Cubical` is
-- still refused -- this one is a *fibrancy* row that `check_fibrant_split`
-- does not yet reach, because the import stops first.
{-# OPTIONS --cubical #-}
module RejPartialLhsFibrancy where

open import Agda.Primitive.Cubical
  renaming ( primIMax to _or_
           ; primINeg to neg_ )

data Wrap (A : Set) : Set where
  wrap : A -> Wrap A

test : (A : Set) (w : Wrap A) (i : I) -> Partial (i or neg i) A
test A (wrap a) i p = a
