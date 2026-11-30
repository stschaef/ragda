{-# OPTIONS --cubical #-}
module RejFibSplitMetaStrict where

-- AccFibSplitMetaCodomain's twin: the codomain is solved to a *strict*
-- type, so the resumed split eliminates the fibrant `Unit` into `SSet`
-- ([SortOfSplitVarError]).
data Unit : Set where
  unit : Unit

data S : SSet where
  s : S

f : (x : Unit) → _
g : (x : Unit) → S

f unit = s
g x = f x
