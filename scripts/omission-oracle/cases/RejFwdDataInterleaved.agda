module RejFwdDataInterleaved where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
data ⊥ : Set where
interleaved mutual
  data D : Set
  f : D → ⊥
  f ()
  data D where c : D
