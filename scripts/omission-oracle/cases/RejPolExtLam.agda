module RejPolExtLam where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
postulate
  A : Set
  op : A → A → A
  a0 : A
f : A → Nat → A
f x = λ { zero → op x x ; (suc m) → x }
bad : ∀ {a b n} → f a n ≡ f b n
bad = refl
