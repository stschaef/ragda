module RejDeBruijnUncaught where
open import ReflectCatchBase

macro
  m : Term → TC ⊤
  m hole = unify hole (var 5 [])

_ : m ≡ 0
_ = refl
