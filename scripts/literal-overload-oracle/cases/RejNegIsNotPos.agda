-- `-5 : Int` is `fromNeg 5` = `neg 5`, so it is not `pos 5`.  A port that
-- dropped the sign (or reused fromNat for a negative literal) accepts.
module RejNegIsNotPos where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

record IsNumber (A : Set) : Set where
  field fromNat : Nat → A
open IsNumber {{...}} public
{-# BUILTIN FROMNAT fromNat #-}

record IsNegative (A : Set) : Set where
  field fromNeg : Nat → A
open IsNegative {{...}} public
{-# BUILTIN FROMNEG fromNeg #-}

data Int : Set where
  pos : Nat → Int
  neg : Nat → Int

instance
  IsNumberInt : IsNumber Int
  IsNumberInt = record { fromNat = pos }
  IsNegativeInt : IsNegative Int
  IsNegativeInt = record { fromNeg = neg }

thm : pos 5 ≡ -5
thm = refl
