-- A definition between two fields is a let in the constructor type
-- (recordConstructorType) and a definition of the record module.
module AccInterleaveLet where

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

t1 : R.dbl r ≡ 6
t1 = refl

t2 : R.m r ≡ 3
t2 = refl
