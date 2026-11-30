-- `let module N = M (not x)` inside a parameterised module and under a
-- lambda: fv = 1 (the module's own b), new = 2 (x and the lambda's y).
module AccLetModuleNested where
open import Prelude0

module M (c : Bool) where
  get : Bool → Bool
  get true  = c
  get false = not c

module P (b : Bool) where
  f : Bool → Bool → Bool
  f x = λ y → let module N = M (not x) in N.get y

w₁ : T (P.f false false true)
w₁ = unit

w₂ : P.f true true false ≡ true
w₂ = refl
