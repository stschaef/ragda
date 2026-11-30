module AccDataFits where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
data D : Set where
  c : Nat → D
un : D → Nat
un (c n) = n
p : un (c 3) ≡ 3
p = refl
