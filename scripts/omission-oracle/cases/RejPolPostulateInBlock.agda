module RejPolPostulateInBlock where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
postulate
  A : Set
  op : A → A → A
  a0 : A
postulate p : A → A
f : A → A
f x = p x
bad : ∀ {a b} → f a ≡ f b
bad = refl
