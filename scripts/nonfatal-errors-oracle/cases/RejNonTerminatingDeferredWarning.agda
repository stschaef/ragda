{-# OPTIONS --cubical #-}
module RejNonTerminatingDeferredWarning where
-- UnsupportedIndexedMatch is a warning whose text is rendered by a second
-- check of a successful run.  A run that recorded an error warning is not
-- successful: it is rejected, whatever else it warned about.
data Unit : Set where
  tt : Unit
data Eq {A : Set} (x : A) : A → Set where
  rfl : Eq x x
sym : {A : Set} {x y : A} → Eq x y → Eq y x
sym rfl = rfl
loop : Unit → Unit
loop x = loop x
