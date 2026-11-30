module RejNatDefinedInParam where
-- The type itself is defined in the parameterised module:
-- BuiltinInParameterisedModule.
module _ (A : Set) where

  data Nat : Set where
    zero : Nat
    suc : Nat → Nat

  {-# BUILTIN NATURAL Nat #-}

  test = 5
