module RejEqZero where
open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

r1 : (0 == 0) ≡ false
r1 = refl
