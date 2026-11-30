module RejCopyDataAbsurdOpen where
open import Agda.Builtin.Nat
data ⊥ : Set where
module M (A : Set) where
  data D : Set where c : A → D
open M Nat
f : D → ⊥
f ()
