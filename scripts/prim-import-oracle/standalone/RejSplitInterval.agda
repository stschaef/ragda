-- `~/agda/test/Fail/NoSplitInterval`: the interval is special-cased out of
-- pattern matching even where a `Setω` datatype would be splittable.
-- `[SplitError.NotADatatype]`; unported, and one of the three reasons
-- `Agda.Primitive.Cubical` is still refused.
{-# OPTIONS --cubical --omega-in-omega #-}
module RejSplitInterval where

open import Agda.Primitive.Cubical
open import Agda.Builtin.Bool

bad : I -> Bool
bad i0 = true
bad i1 = false
