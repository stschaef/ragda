module RejCopyProjTop where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
record Mon : Set₁ where
  field
    C : Set
    op : C → C → C
    e : C
module K (M : Mon) where
  open Mon M
  bad : ∀ {a b} → op a a ≡ op b b
  bad = refl
