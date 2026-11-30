{-# OPTIONS --cubical #-}
-- `IUniv : SSet₁`, which is not `Set₁`: the strict universe does not escape
-- into the fibrant one.
module RejIUnivSet1 where

open import Agda.Primitive.Cubical

bad : Set₁
bad = IUniv
