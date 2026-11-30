-- doubleRound goes through asFinite: Infinity rounds to nothing.  Accepted
-- by a saturating `x.round() as i64`.
module RejRoundInfSaturate where
open import Agda.Builtin.Float
open import Agda.Builtin.Equality
open import Agda.Builtin.Maybe
open import Agda.Builtin.Int

r : primFloatRound (primFloatDiv 1.0 0.0) ≡ just (pos 9223372036854775807)
r = refl
