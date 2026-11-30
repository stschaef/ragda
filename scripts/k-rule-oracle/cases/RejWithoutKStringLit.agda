-- `literalStrategy` (Unify.hs:391) answers `"a" =?= "a"` with a Deletion,
-- and under --without-K a Deletion is refused: agda 2.9.0 says "Cannot
-- eliminate reflexive equation "a" = "a" of type String because K has been
-- disabled".  String is not a data type, so dataStrategy cannot rescue it.
-- ragda answered `Done` for any two equal literals until this case: a WRONG
-- ACCEPT at eaff9d4.
{-# OPTIONS --without-K #-}
module RejWithoutKStringLit where

open import Agda.Builtin.String

data P : String -> Set where
  p : P "a"

g : P "a" -> Set₁
g p = Set
