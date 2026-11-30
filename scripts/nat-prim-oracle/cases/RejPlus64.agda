module RejPlus64 where
open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

r1 : 18446744073709551615 + 1 ≡ 0
r1 = refl
