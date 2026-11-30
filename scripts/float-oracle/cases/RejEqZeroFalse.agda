-- doubleEq 0.0 -0.0 is True.  Accepted by a bitwise primFloatEquality.
module RejEqZeroFalse where
open import Agda.Builtin.Float
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

r : primFloatEquality 0.0 -0.0 ≡ false
r = refl
