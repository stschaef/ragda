module Main where

open import Agda.Builtin.Bool
open import Agda.Builtin.Equality
open import Lib

p : f true ≡ true
p = refl

q : f false ≡ true
q = refl
