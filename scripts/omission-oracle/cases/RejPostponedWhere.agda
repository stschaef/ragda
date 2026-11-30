module RejPostponedWhere where
open import Agda.Builtin.Equality
postulate
  A : Set
  op : A → A → A
data Unit : Set where
  tt : Unit
g : Set
g = Unit
  where
  T : Set
  T = _
  f : T → A → A
  f tt x = op x x
  T-def : T ≡ Unit
  T-def = refl
  bad : ∀ {a b} → f tt a ≡ f tt b
  bad = refl
