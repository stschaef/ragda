module AccOldBuiltin where

data Nat : Set where
  zero : Nat
  suc  : (n : Nat) → Nat

{-# BUILTIN NATURAL Nat #-}
{-# BUILTIN ZERO zero #-}
{-# BUILTIN SUC suc #-}

data _≡_ {A : Set} (x : A) : A → Set where
  refl : x ≡ x

-- The literal is the NATURAL binding's.
foo : 2 ≡ suc (suc zero)
foo = refl
