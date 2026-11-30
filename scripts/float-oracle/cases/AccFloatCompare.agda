-- doubleEq/doubleLe/doubleLt are IEEE (==)/(<=)/(<): NaN is unordered and
-- 0.0 == -0.0.  The predicates likewise, on the values where they differ.
module AccFloatCompare where
open import Agda.Builtin.Float
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

NaN Inf : Float
NaN = primFloatDiv 0.0 0.0
Inf = primFloatDiv 1.0 0.0

e1 : primFloatEquality NaN NaN ≡ false
e1 = refl
e2 : primFloatEquality 0.0 -0.0 ≡ true
e2 = refl
e3 : primFloatEquality 1.0 1.0 ≡ true
e3 = refl
e4 : primFloatEquality NaN (primFloatNegate NaN) ≡ false
e4 = refl
l1 : primFloatInequality NaN NaN ≡ false
l1 = refl
l2 : primFloatInequality -0.0 0.0 ≡ true
l2 = refl
l3 : primFloatInequality 0.0 -0.0 ≡ true
l3 = refl
l4 : primFloatInequality 2.0 1.0 ≡ false
l4 = refl
s1 : primFloatLess -0.0 0.0 ≡ false
s1 = refl
s2 : primFloatLess NaN Inf ≡ false
s2 = refl
s3 : primFloatLess Inf NaN ≡ false
s3 = refl
s4 : primFloatLess 1.0 Inf ≡ true
s4 = refl
s5 : primFloatLess (primFloatNegate Inf) -1.0e308 ≡ true
s5 = refl
p1 : primFloatIsNaN (primFloatNegate NaN) ≡ true
p1 = refl
p2 : primFloatIsNaN Inf ≡ false
p2 = refl
p3 : primFloatIsNegativeZero -0.0 ≡ true
p3 = refl
p4 : primFloatIsNegativeZero 0.0 ≡ false
p4 = refl
p5 : primFloatIsNegativeZero (primFloatNegate 0.0) ≡ true
p5 = refl
p6 : primFloatIsNegativeZero NaN ≡ false
p6 = refl
p7 : primFloatIsInfinite (primFloatNegate Inf) ≡ true
p7 = refl
p8 : primFloatIsInfinite NaN ≡ false
p8 = refl
p9 : primFloatIsInfinite 1.7976931348623157e308 ≡ false
p9 = refl
