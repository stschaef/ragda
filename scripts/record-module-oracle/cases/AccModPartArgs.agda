module AccModPartArgs where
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
r : R
r = record { N 3 }
_ : R.x r ≡ 3
_ = refl
_ : R.y r ≡ 4
_ = refl
