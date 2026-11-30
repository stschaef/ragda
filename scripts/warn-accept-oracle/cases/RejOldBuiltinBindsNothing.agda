module RejOldBuiltinBindsNothing where

data Nat : Set where
  zero : Nat
  suc  : (n : Nat) → Nat

-- ZERO and SUC only warn: they bind nothing, so there are no literals.
{-# BUILTIN ZERO zero #-}
{-# BUILTIN SUC suc #-}

foo : Nat
foo = 2
