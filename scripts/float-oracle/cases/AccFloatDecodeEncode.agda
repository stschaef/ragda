-- doubleDecode normalises to an odd mantissa; doubleEncode range-checks and
-- rounds once, ties to even.  (primFloatDecode 0.0 diverges upstream, so it
-- is not here.)
module AccFloatDecodeEncode where
open import Agda.Builtin.Float
open import Agda.Builtin.Equality
open import Agda.Builtin.Maybe
open import Agda.Builtin.Int
open import Agda.Builtin.Sigma

NaN Inf : Float
NaN = primFloatDiv 0.0 0.0
Inf = primFloatDiv 1.0 0.0

d1 : primFloatDecode 1.0 ≡ just (pos 1 , pos 0)
d1 = refl
d2 : primFloatDecode -6.0 ≡ just (negsuc 2 , pos 1)
d2 = refl
d3 : primFloatDecode 5e-324 ≡ just (pos 1 , negsuc 1073)
d3 = refl
d4 : primFloatDecode NaN ≡ nothing
d4 = refl
d5 : primFloatDecode Inf ≡ nothing
d5 = refl
d6 : primFloatDecode 0.1 ≡ just (pos 3602879701896397 , negsuc 54)
d6 = refl
c1 : primFloatEncode (pos 1) (negsuc 1074) ≡ just 0.0
c1 = refl
c2 : primFloatEncode (pos 3) (negsuc 1074) ≡ just 1.0e-323
c2 = refl
c3 : primFloatEncode (pos 9007199254740991) (pos 971) ≡ just 1.7976931348623157e308
c3 = refl
c4 : primFloatEncode (pos 9007199254740992) (pos 0) ≡ nothing
c4 = refl
c5 : primFloatEncode (pos 1) (pos 972) ≡ nothing
c5 = refl
c6 : primFloatEncode (pos 1) (negsuc 1075) ≡ nothing
c6 = refl
c7 : primFloatEncode (negsuc 2) (pos 1) ≡ just -6.0
c7 = refl
