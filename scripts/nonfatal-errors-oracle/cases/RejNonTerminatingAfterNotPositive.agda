module RejNonTerminatingAfterNotPositive where
open import Agda.Builtin.Nat
-- The positivity warning has the smaller range, so it is the first printed.
data Bad : Set where
  c : (Bad → Bad) → Bad
loop : Nat → Nat
loop x = loop x
