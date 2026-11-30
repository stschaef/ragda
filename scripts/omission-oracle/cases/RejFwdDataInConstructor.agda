module RejFwdDataInConstructor where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
data ⊥ : Set where
data D : Set where
  c : (f : D → ⊥) → D
g : D → ⊥
g (c f) = f (c f)
