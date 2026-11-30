-- Agda's default (fast) reducer computes acosh here; with --no-fast-reduce
-- the same primitive computes cosh (Primitive.hs:958 maps PrimFloatACosh to
-- doubleCosh).  ragda refuses (86) rather than pick one: KNOWN-OVER-REJECT.
module AccKnownACoshLiteral where
open import Agda.Builtin.Float
open import Agda.Builtin.Equality
open import Agda.Builtin.String

a : primShowFloat (primFloatACosh 2.0) ≡ "1.3169578969248166"
a = refl
