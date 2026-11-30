module RejModPartWrongType where
open import Agda.Builtin.Equality
open import Agda.Builtin.Nat
record R : Set where
  field
    x : Nat
    y : Nat
module M where
  x = 1
  y = 2
module M2 where
  y = 9
module N (n : Nat) where
  x = n
  y = suc n
module P where
  z = 7
  private
    y = 3
module Q where
  x = 0
  y = Set
r : R
r = record { Q }
