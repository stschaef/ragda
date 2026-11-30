module RejModOtherwise where
open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

r1 : mod-helper 1 4 2 3 ≡ 0
r1 = refl
