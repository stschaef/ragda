module RejCopyProjWhere where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
record Mon : Set₁ where
  field
    C : Set
    op : C → C → C
    e : C
f : (M : Mon) → Mon.C M → Mon.C M → Set
f M a b = op a a ≡ op b b
  where open Mon M
g : (M : Mon) → ∀ a b → f M a b
g M a b = bad
  where
  open Mon M
  bad : op a a ≡ op b b
  bad = refl
