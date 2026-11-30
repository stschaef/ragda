-- LitFloat equality in conversion is doubleDenotEq (Literal.hs:60): bitwise
-- with all NaNs identified.  So two different NaNs are convertible, and
-- 0.0/-0.0 are not (RejLitZero).  Float literals are not valid patterns, so
-- conversion is the only place this comparison is reachable from source.
module AccFloatLiteral where
open import Agda.Builtin.Float
open import Agda.Builtin.Equality

NaN : Float
NaN = primFloatDiv 0.0 0.0

n1 : NaN ≡ primFloatNegate NaN
n1 = refl
n2 : primFloatSqrt -1.0 ≡ NaN
n2 = refl
n3 : primFloatMinus (primFloatDiv 1.0 0.0) (primFloatDiv 1.0 0.0) ≡ primFloatNegate NaN
n3 = refl

a1 : primFloatPlus 0.1 0.2 ≡ 0.30000000000000004
a1 = refl
a2 : primFloatTimes 2.0 3.5 ≡ 7.0
a2 = refl
a3 : primFloatMinus 1.0 3.0 ≡ -2.0
a3 = refl
a4 : primFloatNegate 0.0 ≡ -0.0
a4 = refl
a5 : primFloatTimes -1.0 0.0 ≡ -0.0
a5 = refl
a6 : primFloatPlus -0.0 0.0 ≡ 0.0
a6 = refl
