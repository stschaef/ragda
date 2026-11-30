module RejModPartRenaming where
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
r = record { x = 0 ; P renaming (z to y) }
_ : R.y r ≡ 3
_ = refl
