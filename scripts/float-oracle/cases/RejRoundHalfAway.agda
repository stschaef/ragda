-- Haskell's round is half-to-even: round 2.5 = 2.  Accepted by f64::round.
module RejRoundHalfAway where
open import Agda.Builtin.Float
open import Agda.Builtin.Equality
open import Agda.Builtin.Maybe
open import Agda.Builtin.Int

r : primFloatRound 2.5 ≡ just (pos 3)
r = refl
