-- A literal *before* the FROMNAT pragma is raw even though no IsNumber Nat
-- instance exists anywhere.
module AccFromNatEarlyRaw where
open import Agda.Builtin.Nat

record IsNumber (A : Set) : Set where
  field fromNat : Nat → A
open IsNumber {{...}} public

early : Nat
early = 3

{-# BUILTIN FROMNAT fromNat #-}
