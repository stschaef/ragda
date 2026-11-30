module RejPolRecParam where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
postulate
  A : Set
  op : A → A → A
  a0 : A
record W (X : A) : Set where
  field w : Nat
bad : ∀ {a b} → W a ≡ W b
bad = refl
