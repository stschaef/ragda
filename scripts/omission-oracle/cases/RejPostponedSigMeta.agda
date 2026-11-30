module RejPostponedSigMeta where
open import Agda.Builtin.Equality
postulate
  A : Set
  op : A → A → A
data Unit : Set where
  tt : Unit
f : _ → A → A
f tt x = op x x
bad : ∀ {a b} → f tt a ≡ f tt b
bad = refl
