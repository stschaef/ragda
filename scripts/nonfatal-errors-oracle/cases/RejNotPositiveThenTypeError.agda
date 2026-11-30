module RejNotPositiveThenTypeError where
open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
data Bad : Set where
  c : (Bad → Bad) → Bad
x : Nat
x = true
