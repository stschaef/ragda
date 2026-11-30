-- As RejLitZero, with the -0.0 computed: 0.0 * -1.0 is -0.0.
module RejLitComputedZero where
open import Agda.Builtin.Float
open import Agda.Builtin.Equality

r : primFloatTimes 0.0 -1.0 ≡ 0.0
r = refl
