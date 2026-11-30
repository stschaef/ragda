-- LitFloat conversion is doubleDenotEq: 0.0 and -0.0 are different literals
-- (agda/agda#2169).  Accepted by f64 == on literals.
module RejLitZero where
open import Agda.Builtin.Float
open import Agda.Builtin.Equality

r : 0.0 ≡ -0.0
r = refl
