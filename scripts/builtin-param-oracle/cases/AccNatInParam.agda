module AccNatInParam where
-- BUILTIN NATURAL inside a parameterised module, naming a type from a
-- parameter-free one (issue #2824): bound inTopContext, so the literal
-- elaborates to the constructors of Nat.
open import Agda.Builtin.Equality

data Nat : Set where
  zero : Nat
  suc : Nat → Nat

module M (A : Set) where

  {-# BUILTIN NATURAL Nat #-}

  test : 2 ≡ suc (suc zero)
  test = refl
