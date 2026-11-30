module RejNonTerminatingStructNotUnfolded where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
-- f fails the termination check, so f 0 does not reduce to 0 and refl is a
-- hard error after the warning; the warning names the rejection.
f : Nat → Nat
f zero = zero
f (suc x) = f (suc x)
p : f 0 ≡ 0
p = refl
