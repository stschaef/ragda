module RejPatSynWithImportWrong where

open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality
open import PatSynLib

isTwo : Nat → Bool
isTwo n with n
... | two = true
... | _   = false

t : isTwo 3 ≡ true
t = refl
