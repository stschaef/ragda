module RejPolWith where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
postulate
  A : Set
  op : A → A → A
  a0 : A
f : A → Nat → A
f x n with n
... | zero = op x x
... | suc m = op x a0
bad : ∀ {a b n} → f a n ≡ f b n
bad = refl
