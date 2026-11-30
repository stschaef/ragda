module RejCopyProjMutualWhere where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
record Mon : Set₁ where
  field
    C : Set
    op : C → C → C
    e : C
mutual
  g : (M : Mon) → ∀ a b → Mon.op M a a ≡ Mon.op M b b
  g M a b = h M a b
  h : (M : Mon) → ∀ a b → Mon.op M a a ≡ Mon.op M b b
  h M a b = bad
    where
    open Mon M
    bad : op a a ≡ op b b
    bad = refl
