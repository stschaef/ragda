module Main where

open import Agda.Builtin.Bool
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import Lib

x : H true
x = tt

y : h zero ≡ zero
y = refl

z : h 1 ≡ h 1
z = refl
