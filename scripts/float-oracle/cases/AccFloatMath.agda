-- The libm rows, and atan2, which is RealFloat's class default rather than
-- C's atan2.  Values from GHC 9.10.3.
module AccFloatMath where
open import Agda.Builtin.Float
open import Agda.Builtin.Equality
open import Agda.Builtin.String

m1 : primFloatSqrt 2.0 ≡ 1.4142135623730951
m1 = refl
m2 : primFloatExp 1.0 ≡ 2.718281828459045
m2 = refl
m3 : primFloatLog 10.0 ≡ 2.302585092994046
m3 = refl
m4 : primFloatSin 1.0 ≡ 0.8414709848078965
m4 = refl
m5 : primFloatCos 1.0 ≡ 0.5403023058681398
m5 = refl
m6 : primFloatTan 1.0 ≡ 1.5574077246549023
m6 = refl
m7 : primFloatASin 0.5 ≡ 0.5235987755982989
m7 = refl
m8 : primFloatACos 0.5 ≡ 1.0471975511965979
m8 = refl
m9 : primFloatATan 1.0 ≡ 0.7853981633974483
m9 = refl
m10 : primFloatSinh 1.0 ≡ 1.1752011936438014
m10 = refl
m11 : primFloatCosh 1.0 ≡ 1.5430806348152437
m11 = refl
m12 : primFloatTanh 0.5 ≡ 0.46211715726000974
m12 = refl
m13 : primFloatASinh 1.0 ≡ 0.881373587019543
m13 = refl
m14 : primFloatPow 2.0 0.5 ≡ 1.4142135623730951
m14 = refl
m15 : primShowFloat (primFloatATan2 0.5 1234567.0) ≡ "4.050002956501937e-7"
m15 = refl
m16 : primShowFloat (primFloatATan2 0.3 -1.0) ≡ "2.850135859111926"
m16 = refl
m17 : primFloatATan2 -0.0 -0.0 ≡ -3.141592653589793
m17 = refl
m18 : primFloatDiv 1.0 3.0 ≡ 0.3333333333333333
m18 = refl
