module RejFwdDataAbsurdMutual where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
data ⊥ : Set where
mutual
  data D : Set where
    c : (⊥ → D) → D
  f : D → ⊥
  f ()
