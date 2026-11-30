module RejMod64 where
open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

r1 : mod-helper 0 2147483648 18446744073709551617 2147483648 ≡ 0
r1 = refl
