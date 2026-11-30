module RejLessZero where
open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

r1 : (0 < 0) ≡ true
r1 = refl
