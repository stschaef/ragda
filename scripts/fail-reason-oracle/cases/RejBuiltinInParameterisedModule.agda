-- tag: BuiltinInParameterisedModule
-- The name is defined inside the parameterised module (issue #2824's
-- lookupSection half).  Its twin, a parameter-free name bound from inside a
-- parameterised module, is test/Succeed/Issue2824Nat (refused: 86).
module RejBuiltinInParameterisedModule where

module M (A : Set) where

  data Nat : Set where
    zero : Nat
    suc  : Nat → Nat

  {-# BUILTIN NATURAL Nat #-}
