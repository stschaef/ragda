-- AccInterleaveLet with a wrong value for the record-module definition.
module RejInterleaveLetValue where

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

record R : Set where
  field n : Nat
  m = suc n
  field p : m ≡ suc n
  dbl : Nat
  dbl = m + m

r : R
r = record { n = 2 ; p = refl }

t1 : R.dbl r ≡ 7
t1 = refl
