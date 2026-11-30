module RejCopyDataAbsurd where
open import Agda.Builtin.Nat
data ⊥ : Set where
module M (A : Set) where
  data D : Set where c : D
module N = M Nat
f : N.D → ⊥
f ()
