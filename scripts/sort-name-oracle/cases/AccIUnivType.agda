{-# OPTIONS --cubical #-}
-- `IUniv : SSet₁` (`univSort IntervalUniv = SSet 1`) and `I : IUniv`:
-- the lines of `Succeed/CubicalPrims` that the old `sort s` typing rejected.
module AccIUnivType where

open import Agda.Primitive
open import Agda.Primitive.Cubical

IUniv' : SSet (lsuc lzero)
IUniv' = IUniv

I' : IUniv
I' = I
