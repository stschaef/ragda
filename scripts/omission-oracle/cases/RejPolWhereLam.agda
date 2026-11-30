module RejPolWhereLam where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
postulate
  A : Set
  op : A → A → A
  a0 : A
f : A → A
f x = g x
  where
  g : A → A
  g = λ y → op y y
bad : ∀ {a b} → f a ≡ f b
bad = refl
