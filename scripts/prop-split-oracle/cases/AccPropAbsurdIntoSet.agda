-- An absurd match on an empty proposition into Set: upstream's split'
-- returns the absurd clause before checkSortOfSplitVar runs.
{-# OPTIONS --prop #-}
module AccPropAbsurdIntoSet where

data ⊥ₚ : Prop where

data Nat : Set where
  zero : Nat

f : ⊥ₚ → Nat
f ()
