-- doubleLe is (<=): NaN is unordered.  Accepted by a primFloatInequality
-- that uses the denotational (total) order.
module RejLeNaN where
open import Agda.Builtin.Float
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

NaN : Float
NaN = primFloatDiv 0.0 0.0

r : primFloatInequality NaN NaN ≡ true
r = refl
