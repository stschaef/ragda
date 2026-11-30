-- FromTerm Integer: negsuc n is -n - 1.  Accepted by a decoder that reads
-- negsuc n as -n.
module RejIntToFloatNegSuc where
open import Agda.Builtin.Float
open import Agda.Builtin.Equality
open import Agda.Builtin.Int

r : primIntToFloat (negsuc 0) ≡ 0.0
r = refl
