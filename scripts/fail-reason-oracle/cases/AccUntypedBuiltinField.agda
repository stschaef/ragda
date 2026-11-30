module AccUntypedBuiltinField where

open import Agda.Builtin.Nat

record FromNat₁ (A : Set) : Set where
  field fromNat : Nat → A
open FromNat₁ ⦃ ... ⦄ public using (fromNat)

{-# BUILTIN FROMNAT fromNat #-}
