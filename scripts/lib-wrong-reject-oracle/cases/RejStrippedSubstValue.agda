-- Twin of AccStrippedSubst: `d` is `b`, so `f 0 5` is 5, not 0.
module RejStrippedSubstValue where

open import Agda.Builtin.Equality
open import Agda.Builtin.Nat

f : Nat → Nat → Nat
f a b with a
f a b | zero with b
f c d | zero | k = d
f a b | suc n with b
f c d | suc n | k = c + n

c₁ : f 0 5 ≡ 0
c₁ = refl
