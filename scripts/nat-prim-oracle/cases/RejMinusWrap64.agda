module RejMinusWrap64 where
open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

r1 : 0 - 1 ≡ 18446744073709551615
r1 = refl
