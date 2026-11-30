-- doubleLt is (<), so -0.0 < 0.0 is False.  Accepted by f64::total_cmp.
module RejLessNegZero where
open import Agda.Builtin.Float
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

r : primFloatLess -0.0 0.0 ≡ true
r = refl
