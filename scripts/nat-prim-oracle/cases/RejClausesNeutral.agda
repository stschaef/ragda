module RejClausesNeutral where
open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

r1 : {n : Nat} → n + 0 ≡ n
r1 = refl
