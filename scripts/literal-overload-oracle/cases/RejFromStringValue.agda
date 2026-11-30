-- `"a" : String` is `fromString "a"`, which this instance makes "b".
module RejFromStringValue where
open import Agda.Builtin.String
open import Agda.Builtin.Equality

primitive primStringAppend : String → String → String

record IsString (A : Set) : Set where
  field fromString : String → A
open IsString {{...}} public
{-# BUILTIN FROMSTRING fromString #-}

instance
  IsStringString : IsString String
  IsStringString = record { fromString = λ s → primStringAppend s s }

a : String
a = "a"

thm : a ≡ primStringAppend "a" "a"
thm = refl
