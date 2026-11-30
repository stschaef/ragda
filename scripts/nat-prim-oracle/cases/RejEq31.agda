module RejEq31 where
open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

r1 : (2147483647 == 2147483648) ≡ true
r1 = refl
