module RejMod where
open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

r1 : mod-helper 0 4 17 4 ≡ 3
r1 = refl
