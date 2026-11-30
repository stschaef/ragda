module RejDeBruijnCaughtWrongValue where
open import ReflectCatchBase

macro
  m : Term → TC ⊤
  m hole = catchTC (unify hole (var 5 [])) (unify hole (lit (nat 0)))

_ : m ≡ 1
_ = refl
