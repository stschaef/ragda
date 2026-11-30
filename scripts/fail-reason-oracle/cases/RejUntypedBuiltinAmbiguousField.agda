module RejUntypedBuiltinAmbiguousField where
-- tag: AmbiguousName

open import Agda.Builtin.Nat

record FromNat₁ (A : Set) : Set where
  field fromNat : Nat → A
open FromNat₁ ⦃ ... ⦄ public using (fromNat)

record FromNat₂ (A : Set) : Set where
  field fromNat : Nat → A
open FromNat₂ ⦃ ... ⦄ public using (fromNat)

{-# BUILTIN FROMNAT fromNat #-}
