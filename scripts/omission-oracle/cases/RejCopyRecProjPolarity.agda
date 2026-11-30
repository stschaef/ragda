module RejCopyRecProjPolarity where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
record Mon : Set₁ where
  field
    C : Set
    op : C → C → C
module Defs (M : Mon) where
  open Mon M
  sq : C → C
  sq x = op x x
module N (M : Mon) = Defs M
module K (M : Mon) where
  open Mon M
  open N M
  bad : ∀ {a b} → sq a ≡ sq b
  bad = refl
