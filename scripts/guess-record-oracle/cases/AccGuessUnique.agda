-- One record in scope has the field `a`, so guessRecordType commits to R
-- and the alias gets type R.
module AccGuessUnique where

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

record R : Set where
  field a : Nat

x = record { a = 1 }

chk : R.a x ≡ 1
chk = refl
