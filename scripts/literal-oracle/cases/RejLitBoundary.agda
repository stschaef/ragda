module RejLitBoundary where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

-- 2^31 would be the immediate id of 0.
wrong : 0 ≡ 2147483648
wrong = refl
