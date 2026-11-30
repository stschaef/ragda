-- A function defined through a record field: its argument used only as an
-- argument of the projection must not come out Nonvariant (a WRONG ACCEPT
-- before: compareElims skipped it).
module RejPolProjViaFun where

open import Agda.Builtin.Nat renaming (Nat to ℕ)
open import Agda.Builtin.Equality

record RawMonoid : Set₁ where
  field
    Carrier : Set
    _∙_     : Carrier → Carrier → Carrier
    ε       : Carrier

module Defs (M : RawMonoid) where
  open RawMonoid M
  _×_ : ℕ → Carrier → Carrier
  0     × x = ε
  suc n × x = x ∙ (n × x)

  bad : ∀ {m a b} → (m × a) ≡ (m × b)
  bad = refl
