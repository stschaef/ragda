{-# OPTIONS --cubical #-}
-- **Must-fail row.**  A sort is not its own type: `IUniv : SSet₁`, not
-- `IUniv : IUniv`.  The old typing (`sort s` for a BUILTIN sort's name,
-- where upstream's Rules/Builtin.hs:1045 has `sort $ univSort s`) accepted
-- this file.
module RejIUnivSelf where

open import Agda.Primitive.Cubical

bad : IUniv
bad = IUniv
