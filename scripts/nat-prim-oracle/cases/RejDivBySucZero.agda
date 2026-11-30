module RejDivBySucZero where
open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

r1 : div-helper 0 0 9 0 ≡ 0
r1 = refl
