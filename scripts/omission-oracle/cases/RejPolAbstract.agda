module RejPolAbstract where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
postulate
  A : Set
  op : A → A → A
  a0 : A
abstract
  f : A → A
  f x = a0
bad : ∀ {a b} → f a ≡ f b
bad = refl
