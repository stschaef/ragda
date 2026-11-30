-- doubleEncode refuses a mantissa above maxMantissa = 2^53 - 1.  Accepted
-- without the range check.
module RejEncodeNoRangeCheck where
open import Agda.Builtin.Float
open import Agda.Builtin.Equality
open import Agda.Builtin.Maybe
open import Agda.Builtin.Int

r : primFloatEncode (pos 9007199254740992) (pos 0) ≡ just 9007199254740992.0
r = refl
