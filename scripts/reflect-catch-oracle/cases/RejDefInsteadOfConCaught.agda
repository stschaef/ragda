module RejDefInsteadOfConCaught where
open import ReflectCatchBase

-- `con` applied to a function: DefInsteadOfCon, not for catchTC.
macro
  m : Term → TC ⊤
  m hole = catchTC (unify hole (con (quote _+_) [])) (unify hole (lit (nat 0)))

_ : m ≡ 0
_ = refl
