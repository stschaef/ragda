-- doubleDecode normalises: decode 1.0 = (1, 0), not decodeFloat's
-- (2^52, -52).  Accepted without the normalise step.
module RejDecodeUnnormalised where
open import Agda.Builtin.Float
open import Agda.Builtin.Equality
open import Agda.Builtin.Maybe
open import Agda.Builtin.Int
open import Agda.Builtin.Sigma

r : primFloatDecode 1.0 ≡ just (pos 4503599627370496 , negsuc 51)
r = refl
