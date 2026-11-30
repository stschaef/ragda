module RejPolProjModRec where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
record Mon : Set₁ where
  field
    C : Set
    op : C → C → C
    e : C
module Defs (M : Mon) where
  open Mon M
  pow : Nat → C → C
  pow zero x = e
  pow (suc n) x = op x (pow n x)
  bad : ∀ {m a b} → pow m a ≡ pow m b
  bad = refl
