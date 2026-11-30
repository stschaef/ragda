module Main where
open import B

f : Nat → Nat
f two = 10
f n   = n

t : f 2 ≡ 10
t = refl

u : isTwo two ≡ 1
u = refl
