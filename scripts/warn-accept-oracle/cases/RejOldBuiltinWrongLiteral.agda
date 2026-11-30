module RejOldBuiltinWrongLiteral where

data Nat : Set where
  zero : Nat
  suc  : (n : Nat) → Nat

{-# BUILTIN NATURAL Nat #-}
{-# BUILTIN ZERO zero #-}
{-# BUILTIN SUC suc #-}

data _≡_ {A : Set} (x : A) : A → Set where
  refl : x ≡ x

foo : 2 ≡ suc zero
foo = refl
