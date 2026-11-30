module AccDeBruijnCaught where
open import ReflectCatchBase

-- A de Bruijn index out of scope is a TypeError (ReflectedToAbstract's
-- mkVar), raised inside `unify`: catchTC catches it.
macro
  m : Term → TC ⊤
  m hole = catchTC (unify hole (var 5 [])) (unify hole (lit (nat 0)))

_ : m ≡ 0
_ = refl
