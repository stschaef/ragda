module RejPolProjArgRec where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
record Mon : Set₁ where
  field
    C : Set
    op : C → C → C
    e : C
pow : (M : Mon) → Nat → Mon.C M → Mon.C M
pow M zero x = Mon.e M
pow M (suc n) x = Mon.op M x (pow M n x)
bad : ∀ {M m a b} → pow M m a ≡ pow M m b
bad = refl
