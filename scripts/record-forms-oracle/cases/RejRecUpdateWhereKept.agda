-- AccRecUpdateWhere's r' claimed to have changed a field it kept.
module RejRecUpdateWhereKept where

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

record R : Set where
  field
    a b c : Nat

r : R
r = record { a = 1 ; b = 2 ; c = 3 }

r' : R
r' = record r where
  n = 4
  b = n * n

_ : r' ≡ record { a = 1 ; b = 16 ; c = 2 }
_ = refl
