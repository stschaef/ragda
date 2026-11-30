module RejPostModuleTop where
open import Agda.Builtin.Equality
postulate
  A : Set
  op : A → A → A
data Unit : Set where
  tt : Unit
module W where
  T : Set
  T = _
  module V where
    f : T → A → A
    f tt x = op x x
  T-def : T ≡ Unit
  T-def = refl
  bad : ∀ {a b} → V.f tt a ≡ V.f tt b
  bad = refl
