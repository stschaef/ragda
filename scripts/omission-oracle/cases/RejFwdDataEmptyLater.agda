module RejFwdDataEmptyLater where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
data ⊥ : Set where
data D : Set
lem : D → ⊥
data D where c : D
lem ()
