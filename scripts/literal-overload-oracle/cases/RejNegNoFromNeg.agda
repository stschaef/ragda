-- A negative literal with FROMNEG unbound is NoBindingForBuiltin, even
-- with FROMNAT bound and an Int instance (Fail/NegativeIntegerLiteral).
module RejNegNoFromNeg where
open import Agda.Builtin.Nat

record IsNumber (A : Set) : Set where
  field fromNat : Nat → A
open IsNumber {{...}} public
{-# BUILTIN FROMNAT fromNat #-}

instance
  IsNumberNat : IsNumber Nat
  IsNumberNat = record { fromNat = λ n → n }

n : Nat
n = -1
