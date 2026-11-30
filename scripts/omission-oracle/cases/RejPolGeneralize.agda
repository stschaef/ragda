module RejPolGeneralize where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
postulate
  A : Set
  op : A → A → A
  a0 : A
variable a : A
f : A → A
f x = op x x
lemma : f a ≡ f a
lemma = refl
bad : ∀ {a b} → f a ≡ f b
bad = refl
