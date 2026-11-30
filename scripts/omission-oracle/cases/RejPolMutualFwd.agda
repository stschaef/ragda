module RejPolMutualFwd where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
postulate
  A : Set
  op : A → A → A
  a0 : A
f : A → A
g : A → A
f x = g x
g x = op x x
bad : ∀ {a b} → f a ≡ f b
bad = refl
