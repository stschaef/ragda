-- doubleEq is (==), not doubleDenotEq: NaN /= NaN.  Accepted by a
-- primFloatEquality that compares Literals (denotationally).
module RejEqNaNTrue where
open import Agda.Builtin.Float
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

NaN : Float
NaN = primFloatDiv 0.0 0.0

r : primFloatEquality NaN NaN ≡ true
r = refl
