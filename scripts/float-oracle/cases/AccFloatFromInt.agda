-- intToDouble at Nat and Integer: correctly rounded, ties to even; the
-- Integer argument decodes through pos/negsuc after reducing it.
module AccFloatFromInt where
open import Agda.Builtin.Float
open import Agda.Builtin.Equality
open import Agda.Builtin.Int
open import Agda.Builtin.Nat

i1 : primNatToFloat 18446744073709553664 ≡ 1.8446744073709552e19
i1 = refl
i2 : primNatToFloat 18446744073709553665 ≡ 1.8446744073709556e19
i2 = refl
i3 : primIntToFloat (negsuc 0) ≡ -1.0
i3 = refl
i4 : primIntToFloat (pos 0) ≡ 0.0
i4 = refl
i5 : primIntToFloat (negsuc (2 + 3)) ≡ -6.0
i5 = refl

neg : Nat → Int
neg n = negsuc n

i6 : primIntToFloat (neg 4) ≡ -5.0
i6 = refl
i7 : primRatioToFloat (neg 0) (pos (1 + 1)) ≡ -0.5
i7 = refl
i8 : primNatToFloat (suc (suc zero)) ≡ 2.0
i8 = refl
