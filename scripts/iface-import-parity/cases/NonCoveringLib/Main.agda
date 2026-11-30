module Main where

open import Agda.Builtin.Bool
open import Agda.Builtin.Equality
open import Lib

x : F true
x = tt

p : f true ≡ false
p = refl
