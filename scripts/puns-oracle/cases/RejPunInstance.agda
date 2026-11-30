{-# OPTIONS --hidden-argument-puns #-}
module RejPunInstance where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

f : ⦃ m n : Nat ⦄ → Nat
f ⦃ n ⦄ = n

test : f ⦃ 1 ⦄ ⦃ 2 ⦄ ≡ 1
test = refl
