module RejPolProjLike where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
postulate
  A : Set
  op : A → A → A
  a0 : A
record R : Set where
  field g : A → A
open R
h : R → A → A
h r x = g r x
bad : ∀ {r a b} → h r a ≡ h r b
bad = refl
