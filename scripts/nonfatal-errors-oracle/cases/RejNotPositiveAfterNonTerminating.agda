module RejNotPositiveAfterNonTerminating where
open import Agda.Builtin.Nat
loop : Nat → Nat
loop x = loop x
data Bad : Set where
  c : (Bad → Bad) → Bad
