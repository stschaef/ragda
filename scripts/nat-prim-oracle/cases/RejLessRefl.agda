module RejLessRefl where
open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

r1 : (5 < 5) ≡ true
r1 = refl
