module RejLitEq where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

wrong : 2147483647 ≡ 2147483648
wrong = refl
