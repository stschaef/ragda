module RejPolInstance where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
postulate
  A : Set
  op : A → A → A
  a0 : A
record C : Set where
  field m : A
open C {{...}}
f : A → A
f x = m {{record { m = op x x }}}
bad : ∀ {a b} → f a ≡ f b
bad = refl
