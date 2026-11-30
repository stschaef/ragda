-- round (-2.5) = -2 = negsuc 1.  Accepted by f64::round (-3 = negsuc 2).
module RejRoundNegHalfAway where
open import Agda.Builtin.Float
open import Agda.Builtin.Equality
open import Agda.Builtin.Maybe
open import Agda.Builtin.Int

r : primFloatRound -2.5 ≡ just (negsuc 2)
r = refl
