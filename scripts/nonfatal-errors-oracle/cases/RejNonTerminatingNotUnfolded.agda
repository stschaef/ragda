module RejNonTerminatingNotUnfolded where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
-- The function is kept with funTerminates = Just False, so the conversion
-- check below does not unfold it (it would loop).
loop : Nat → Nat
loop x = loop (suc x)
p : loop 0 ≡ 0
p = refl
