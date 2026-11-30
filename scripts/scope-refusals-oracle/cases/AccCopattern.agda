module AccCopattern where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
record W : Set where
  field out : Nat
open W
w : W
out w = 3
p : out w ≡ 3
p = refl
