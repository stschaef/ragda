module RejFwdDataEmptyInType where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
data ⊥ : Set where
data D : Set
data E : Set where
  e : (D → ⊥) → E
data D where c : D
g : E → ⊥
g (e k) = k c
h : E
h = e (λ ())
