module RejLit20 where
open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

g : Nat → Bool
g 5 = true
g 20 = true
g _ = false

wrong : g (25 - 5) ≡ false
wrong = refl
