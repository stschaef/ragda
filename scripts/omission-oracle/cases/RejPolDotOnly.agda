module RejPolDotOnly where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
postulate
  A : Set
  op : A → A → A
  a0 : A
f : (x : A) → (y : A) → x ≡ y → A
f .y y refl = op y y
bad : ∀ {a b} → f a a refl ≡ f b b refl
bad = refl
