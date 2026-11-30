module RejPolRewrite where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
postulate
  A : Set
  op : A → A → A
  a0 : A
f : (n : Nat) → n ≡ 0 → A → A
f n p x rewrite p = op x x
bad : ∀ {a b} → f 0 refl a ≡ f 0 refl b
bad = refl
