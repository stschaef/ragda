module RejLess64 where
open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

r1 : (18446744073709551616 < 18446744073709551615) ≡ true
r1 = refl
