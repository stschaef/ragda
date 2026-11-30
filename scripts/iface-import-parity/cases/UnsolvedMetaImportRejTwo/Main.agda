module Main where

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import Mid

p : hole ≡ hole
p = refl

q : (n : Nat) → under n ≡ under n
q n = refl

r : two ≡ suc hole
r = mid

-- Two holes are two postulates.
bad : hole ≡ other
bad = refl
