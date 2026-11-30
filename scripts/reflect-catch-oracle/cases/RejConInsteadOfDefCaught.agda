module RejConInsteadOfDefCaught where
open import ReflectCatchBase

-- `def` applied to a constructor: ConInsteadOfDef, not for catchTC.
macro
  m : Term → TC ⊤
  m hole = catchTC (unify hole (def (quote zero) [])) (unify hole (lit (nat 0)))

_ : m ≡ 0
_ = refl
