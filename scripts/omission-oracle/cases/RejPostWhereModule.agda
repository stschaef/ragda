module RejPostWhereModule where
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
  module W where
    f : T → A → A
    f tt x = op x x
  T-def : T ≡ Unit
  T-def = refl
  bad : ∀ {a b} → W.f tt a ≡ W.f tt b
  bad = refl
