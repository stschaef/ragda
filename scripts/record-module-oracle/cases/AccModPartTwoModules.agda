module AccModPartTwoModules where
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
r = record { M hiding (y) ; N 4 hiding (x) }
_ : R.x r ≡ 1
_ = refl
_ : R.y r ≡ 5
_ = refl
