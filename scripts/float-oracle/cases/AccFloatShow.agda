-- primShowFloat is GHC's show: floatToDigits has exclusive rounding
-- boundaries (1e23), and formatRealFloat switches to exponent form outside
-- [0.1, 10^7).
module AccFloatShow where
open import Agda.Builtin.Float
open import Agda.Builtin.Equality
open import Agda.Builtin.String

NaN Inf : Float
NaN = primFloatDiv 0.0 0.0
Inf = primFloatDiv 1.0 0.0

s1 : primShowFloat -0.0 ≡ "-0.0"
s1 = refl
s2 : primShowFloat 0.0 ≡ "0.0"
s2 = refl
s3 : primShowFloat NaN ≡ "NaN"
s3 = refl
s4 : primShowFloat (primFloatNegate NaN) ≡ "NaN"
s4 = refl
s5 : primShowFloat Inf ≡ "Infinity"
s5 = refl
s6 : primShowFloat (primFloatNegate Inf) ≡ "-Infinity"
s6 = refl
s7 : primShowFloat 1e23 ≡ "9.999999999999999e22"
s7 = refl
s8 : primShowFloat 1.0e7 ≡ "1.0e7"
s8 = refl
s9 : primShowFloat 9999999.0 ≡ "9999999.0"
s9 = refl
s10 : primShowFloat 0.1 ≡ "0.1"
s10 = refl
s11 : primShowFloat 0.01 ≡ "1.0e-2"
s11 = refl
s12 : primShowFloat 5e-324 ≡ "5.0e-324"
s12 = refl
s13 : primShowFloat -1.5 ≡ "-1.5"
s13 = refl
s14 : primShowFloat 100.0 ≡ "100.0"
s14 = refl
s15 : primShowFloat 1.7976931348623157e308 ≡ "1.7976931348623157e308"
s15 = refl
s16 : primShowFloat 12345678.0 ≡ "1.2345678e7"
s16 = refl
s17 : primShowFloat (primFloatPlus 0.1 0.2) ≡ "0.30000000000000004"
s17 = refl
