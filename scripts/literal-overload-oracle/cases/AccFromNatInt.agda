-- Test/Succeed/OverloadedNat's shape, self-contained: `5 : Int` is
-- `fromNat 5` = `pos 5`, and `-5 : Int` is `fromNeg 5` = `neg 5`.
module AccFromNatInt where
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
  IsNumberNat : IsNumber Nat
  IsNumberNat = record { fromNat = λ n → n }
  IsNumberInt : IsNumber Int
  IsNumberInt = record { fromNat = pos }
  IsNegativeInt : IsNegative Int
  IsNegativeInt = record { fromNeg = neg }

fiveN : Nat
fiveN = 5

fiveZ : Int
fiveZ = 5

minusFive : Int
minusFive = -5

thm : pos 5 ≡ 5
thm = refl

thm′ : neg 5 ≡ -5
thm′ = refl

thm″ : fiveN ≡ suc (suc (suc (suc (suc zero))))
thm″ = refl
