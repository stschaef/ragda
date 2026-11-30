-- FROMNAT is already bound by the import; binding it again is
-- DuplicateBuiltinBinding.
module RejDuplicateFromNat where
open import Agda.Builtin.Nat
open import LitOv.Number

myFromNat : Nat → Nat
myFromNat n = n

{-# BUILTIN FROMNAT myFromNat #-}
