module RejPolIrrelevantUse where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
postulate
  A : Set
  op : A → A → A
  a0 : A
f : A → A
f x = op x x
g : .(z : Nat) → A → A
g _ x = f x
bad : ∀ {a b} → g 0 a ≡ g 0 b
bad = refl
