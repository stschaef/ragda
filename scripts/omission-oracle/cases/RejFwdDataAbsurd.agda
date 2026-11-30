module RejFwdDataAbsurd where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
data ⊥ : Set where
data D : Set
f : D → ⊥
f ()
data D where c : D
