module RejCopyModAppInWhere where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
record Mon : Set₁ where
  field
    C : Set
    op : C → C → C
    e : C
module P (M : Mon) (x : Mon.C M) where
  open Mon M
  y : C
  y = op x x
g : (M : Mon) → ∀ a b → P.y M a ≡ P.y M b
g M a b = bad
  where
  module Q = P M
  bad : Q.y a ≡ Q.y b
  bad = refl
