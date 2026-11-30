-- doubleRound/Floor/Ceiling = fmap round/floor/ceiling . asFinite: Haskell's
-- round is half-to-even, and NaN/±Infinity are nothing.
module AccFloatRound where
open import Agda.Builtin.Float
open import Agda.Builtin.Equality
open import Agda.Builtin.Maybe
open import Agda.Builtin.Int

NaN Inf : Float
NaN = primFloatDiv 0.0 0.0
Inf = primFloatDiv 1.0 0.0

r1 : primFloatRound 2.5 ≡ just (pos 2)
r1 = refl
r2 : primFloatRound 1.5 ≡ just (pos 2)
r2 = refl
r3 : primFloatRound 0.5 ≡ just (pos 0)
r3 = refl
r4 : primFloatRound -2.5 ≡ just (negsuc 1)
r4 = refl
r5 : primFloatRound -0.5 ≡ just (pos 0)
r5 = refl
r6 : primFloatRound 2.5000000000000004 ≡ just (pos 3)
r6 = refl
r7 : primFloatRound Inf ≡ nothing
r7 = refl
r8 : primFloatRound (primFloatNegate Inf) ≡ nothing
r8 = refl
r9 : primFloatRound NaN ≡ nothing
r9 = refl
f1 : primFloatFloor -0.5 ≡ just (negsuc 0)
f1 = refl
f2 : primFloatFloor -0.0 ≡ just (pos 0)
f2 = refl
f3 : primFloatFloor NaN ≡ nothing
f3 = refl
f4 : primFloatFloor 1e20 ≡ just (pos 100000000000000000000)
f4 = refl
c1 : primFloatCeiling -0.5 ≡ just (pos 0)
c1 = refl
c2 : primFloatCeiling 0.1 ≡ just (pos 1)
c2 = refl
c3 : primFloatCeiling Inf ≡ nothing
c3 = refl
