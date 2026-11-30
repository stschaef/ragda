module RejLit5 where
open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

g : Nat → Bool
g 5 = true
g _ = false

wrong : g (2 + 3) ≡ false
wrong = refl
