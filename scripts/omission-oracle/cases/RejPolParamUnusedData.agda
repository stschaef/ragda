module RejPolParamUnusedData where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
postulate
  A : Set
  op : A → A → A
  a0 : A
data D (X : A) : Set where
  c : D X
bad : ∀ {a b} → D a ≡ D b
bad = refl
