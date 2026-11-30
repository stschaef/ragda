module RejWithWhereValue where

open import Agda.Builtin.Equality
open import Agda.Builtin.Nat

f : Nat → Nat
f x with g x where
  g : Nat → Nat
  g n = suc n
f x | y = y

t : f 1 ≡ 1
t = refl
