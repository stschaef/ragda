-- With FROMSTRING bound and in scope and no IsString String instance, even
-- `"hi" : String` is `fromString "hi"` and has no instance.  A port that
-- kept the literal raw accepts.
module RejFromStringNotRaw where
open import Agda.Builtin.String

record IsString (A : Set) : Set where
  field fromString : String → A
open IsString {{...}} public
{-# BUILTIN FROMSTRING fromString #-}

s : String
s = "hi"
