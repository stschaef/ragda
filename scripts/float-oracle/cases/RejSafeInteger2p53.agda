-- maxMantissa is 2^53 - 1, so 2^53 is not a safe integer.  Accepted by a
-- bound of |x| <= 2^53.
module RejSafeInteger2p53 where
open import Agda.Builtin.Float
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

r : primFloatIsSafeInteger 9007199254740992.0 ≡ true
r = refl
