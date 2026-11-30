{-# OPTIONS --prop #-}
module Main where
open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality
open import Lib

t1 : (r : R) → r ≡ mk (n r)
t1 r = refl

t2 : f 0 ≡ 1
t2 = refl

t3 : unwrap ≡ 3
t3 = refl

t4 : h 0 ≡ true
t4 = refl

t5 : M2.add 1 ≡ 3
t5 = refl
