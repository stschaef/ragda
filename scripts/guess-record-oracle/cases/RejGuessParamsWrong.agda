-- ragda-error: UnequalTerms
-- AccGuessParams, but the check claims the box holds false.
module RejGuessParamsWrong where

open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

record Box (A : Set) : Set where
  field unbox : A

x = record { unbox = true }

chk : Box.unbox x ≡ false
chk = refl
