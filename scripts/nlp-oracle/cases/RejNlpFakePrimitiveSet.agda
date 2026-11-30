-- isNameOfUniv asks the BUILTIN table (Monad/Builtin.hs:588), not the
-- shape of the name: a postulate called Set in a module called Primitive
-- is not the universe.
{-# OPTIONS --no-import-sorts #-}
module RejNlpFakePrimitiveSet where

open import Agda.Builtin.Equality
import Agda.Primitive

module Primitive where
  postulate
    Set : Agda.Primitive.Set₁

bad : Primitive.Set ≡ Agda.Primitive.Set
bad = refl
