-- `"hi" : Name` is `fromString "hi"`, and `"hi" : String` is
-- `fromString "hi"` at the String instance.
module AccFromString where
open import Agda.Builtin.String
open import Agda.Builtin.Equality

record IsString (A : Set) : Set where
  field fromString : String → A
open IsString {{...}} public
{-# BUILTIN FROMSTRING fromString #-}

data Name : Set where
  name : String → Name

instance
  IsStringName : IsString Name
  IsStringName = record { fromString = name }
  IsStringString : IsString String
  IsStringString = record { fromString = λ s → s }

hi : Name
hi = "hi"

thm : hi ≡ name "hi"
thm = refl
