{-# OPTIONS --cubical #-}
-- `I : IUniv`, and an `IUniv` type does not escape into `Set`.
module RejIInSet where

open import Agda.Primitive.Cubical

bad : Set
bad = I
