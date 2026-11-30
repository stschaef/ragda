-- doubleToWord64 NaN is Nothing.  Accepted by Some(f64::to_bits): x86-64's
-- 0/0 is 0xFFF8000000000000.
module RejWordNaNBits where
open import Agda.Builtin.Float
open import Agda.Builtin.Equality
open import Agda.Builtin.Maybe
open import Agda.Builtin.Word

NaN : Float
NaN = primFloatDiv 0.0 0.0

r : primFloatToWord64 NaN ≡ just (primWord64FromNat 18444492273895866368)
r = refl
