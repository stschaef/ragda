-- doubleToRatio (NaN = (0,0), ±Infinity = (±1,0), else toRational) and
-- ratioToDouble (d = 0 by the sign of n, else fromRational, correctly rounded).
module AccFloatRatio where
open import Agda.Builtin.Float
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality
open import Agda.Builtin.Int
open import Agda.Builtin.Sigma

NaN Inf : Float
NaN = primFloatDiv 0.0 0.0
Inf = primFloatDiv 1.0 0.0

t1 : primFloatToRatio 0.75 ≡ (pos 3 , pos 4)
t1 = refl
t2 : primFloatToRatio NaN ≡ (pos 0 , pos 0)
t2 = refl
t3 : primFloatToRatio Inf ≡ (pos 1 , pos 0)
t3 = refl
t4 : primFloatToRatio (primFloatNegate Inf) ≡ (negsuc 0 , pos 0)
t4 = refl
t5 : primFloatToRatio -0.0 ≡ (pos 0 , pos 1)
t5 = refl
t6 : primFloatToRatio 0.1 ≡ (pos 3602879701896397 , pos 36028797018963968)
t6 = refl
t7 : primFloatToRatio -6.0 ≡ (negsuc 5 , pos 1)
t7 = refl
q1 : primRatioToFloat (pos 1) (pos 3) ≡ 0.3333333333333333
q1 = refl
q2 : primRatioToFloat (pos 7) (negsuc 1) ≡ -3.5
q2 = refl
q3 : primFloatIsNaN (primRatioToFloat (pos 0) (pos 0)) ≡ true
q3 = refl
q4 : primRatioToFloat (negsuc 2) (pos 0) ≡ primFloatNegate Inf
q4 = refl
q5 : primRatioToFloat (pos 0) (negsuc 4) ≡ 0.0
q5 = refl
