module RejPolLet where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
postulate
  A : Set
  op : A → A → A
  a0 : A
f : A → A
f x = let y = op x x in y
bad : ∀ {a b} → f a ≡ f b
bad = refl
