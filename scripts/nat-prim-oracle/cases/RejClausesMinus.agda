module RejClausesMinus where
open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

r1 : {n : Nat} → n - 0 ≡ 0
r1 = refl
