module RejLitSuc where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

wrong : suc 2147483647 ≡ 2147483647
wrong = refl
