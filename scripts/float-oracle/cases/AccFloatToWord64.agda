-- doubleToWord64: Nothing for every NaN (so two NaNs with different payloads
-- agree), the bit pattern otherwise (so 0.0 and -0.0 differ).
module AccFloatToWord64 where
open import Agda.Builtin.Float
open import Agda.Builtin.Equality
open import Agda.Builtin.Maybe
open import Agda.Builtin.Word

NaN : Float
NaN = primFloatDiv 0.0 0.0

w1 : primFloatToWord64 NaN ≡ nothing
w1 = refl
w2 : primFloatToWord64 (primFloatNegate NaN) ≡ nothing
w2 = refl
w3 : primFloatToWord64 NaN ≡ primFloatToWord64 (primFloatNegate NaN)
w3 = refl
w4 : primFloatToWord64 0.0 ≡ just (primWord64FromNat 0)
w4 = refl
w5 : primFloatToWord64 -0.0 ≡ just (primWord64FromNat 9223372036854775808)
w5 = refl
w6 : primFloatToWord64 1.0 ≡ just (primWord64FromNat 4607182418800017408)
w6 = refl
w7 : primFloatToWord64 (primFloatSqrt -1.0) ≡ nothing
w7 = refl
