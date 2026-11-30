module RejEq64 where
open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

r1 : (18446744073709551616 == 0) ≡ true
r1 = refl
