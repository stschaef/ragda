-- The accepting twin of RejFromNatNotRaw: `5 : Nat` is `fromNat 5` = 6.
module AccFromNatNotRaw where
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

thm : five ≡ suc (suc (suc (suc (suc (suc zero)))))
thm = refl

-- A literal *pattern* is never overloaded: `f 0` matches zero, not fromNat 0.
f : Nat → Nat
f 0 = zero
f (suc n) = n

thm′ : f zero ≡ zero
thm′ = refl
