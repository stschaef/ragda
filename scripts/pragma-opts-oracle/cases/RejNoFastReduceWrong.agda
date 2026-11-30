{-# OPTIONS --no-fast-reduce #-}
module RejNoFastReduceWrong where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
f : Nat → Nat
f zero = 1
f (suc n) = 2 * f n
ok : f 10 ≡ 1023
ok = refl
