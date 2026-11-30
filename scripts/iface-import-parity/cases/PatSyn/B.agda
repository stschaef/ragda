module B where
open import Agda.Builtin.Nat public
open import Agda.Builtin.Equality public

pattern two = suc (suc zero)

isTwo : Nat → Nat
isTwo two = 1
isTwo _   = 0
