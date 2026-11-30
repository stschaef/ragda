{-# OPTIONS --hidden-argument-puns #-}
module AccPunInstance where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

f : ⦃ m n : Nat ⦄ → Nat
f ⦃ n ⦄ = n

test : f ⦃ 1 ⦄ ⦃ 2 ⦄ ≡ 2
test = refl
