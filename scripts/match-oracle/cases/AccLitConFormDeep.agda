module AccLitConFormDeep where
open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

g : Nat → Bool → Bool
g 1 false = true
g (suc n) true = false
g n b = true

t : g 1 true ≡ false
t = refl
