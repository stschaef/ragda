module RejCopyFunMutualWhere where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
record Mon : Set₁ where
  field
    C : Set
    op : C → C → C
    e : C
module D (M : Mon) where
  open Mon M
  sq : C → C
  sq x = op x x
mutual
  g : (M : Mon) → ∀ a b → D.sq M a ≡ D.sq M b
  g M a b = h M a b
  h : (M : Mon) → ∀ a b → D.sq M a ≡ D.sq M b
  h M a b = bad
    where
    open D M
    bad : sq a ≡ sq b
    bad = refl
