module RejPolCopat where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
postulate
  A : Set
  op : A → A → A
  a0 : A
f : A → Σ A (λ _ → A)
f x .fst = op x x
f x .snd = a0
bad : ∀ {a b} → f a ≡ f b
bad = refl
