-- An instance of C, in a module U does not import.
module I where
open import Agda.Builtin.Nat
open import Cl
instance
  cNat : C Nat
  cNat = record { it = 0 }
