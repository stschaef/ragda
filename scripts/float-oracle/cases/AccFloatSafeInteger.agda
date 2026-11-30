-- isSafeInteger: integral and within ±(2^53 - 1).
module AccFloatSafeInteger where
open import Agda.Builtin.Float
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

NaN Inf : Float
NaN = primFloatDiv 0.0 0.0
Inf = primFloatDiv 1.0 0.0

i1 : primFloatIsSafeInteger 9007199254740991.0 ≡ true
i1 = refl
i2 : primFloatIsSafeInteger 9007199254740992.0 ≡ false
i2 = refl
i3 : primFloatIsSafeInteger -9007199254740991.0 ≡ true
i3 = refl
i4 : primFloatIsSafeInteger -9007199254740992.0 ≡ false
i4 = refl
i5 : primFloatIsSafeInteger -0.0 ≡ true
i5 = refl
i6 : primFloatIsSafeInteger 0.5 ≡ false
i6 = refl
i7 : primFloatIsSafeInteger NaN ≡ false
i7 = refl
i8 : primFloatIsSafeInteger Inf ≡ false
i8 = refl
