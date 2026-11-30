-- With FROMNAT bound and in scope, `5 : Nat` is `fromNat 5`, and this
-- instance's fromNat is `suc`.  So `five` is six: a port that kept the
-- literal raw accepts the refl below.
module RejFromNatNotRaw where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

record IsNumber (A : Set) : Set where
  field fromNat : Nat → A
open IsNumber {{...}} public
{-# BUILTIN FROMNAT fromNat #-}

instance
  IsNumberNat : IsNumber Nat
  IsNumberNat = record { fromNat = suc }

five : Nat
five = 5

thm : five ≡ suc (suc (suc (suc (suc zero))))
thm = refl
