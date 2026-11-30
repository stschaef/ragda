module RejUsingData where

open import UsingBase

-- A data constructor is not an irrefutable pattern, even with one
-- constructor (checkLeftHandSide's LetLHS: ShouldBeRecordPattern).
unbox : Box → Nat
unbox x using box n ← x = n
