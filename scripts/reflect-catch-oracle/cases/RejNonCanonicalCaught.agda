module RejNonCanonicalCaught where
open import ReflectCatchBase

postulate stuck : TC ⊤

-- A postulated computation: NonCanonical, not for catchTC.
macro
  m : Term → TC ⊤
  m hole = catchTC stuck (unify hole (lit (nat 0)))

_ : m ≡ 0
_ = refl
