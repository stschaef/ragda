{-# OPTIONS --no-fast-reduce #-}
module AccNoFastReduce where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
f : Nat → Nat
f zero = 1
f (suc n) = 2 * f n
ok : f 10 ≡ 1024
ok = refl
