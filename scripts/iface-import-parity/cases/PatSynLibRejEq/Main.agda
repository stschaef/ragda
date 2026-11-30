module Main where
open import Re

f : Nat → Nat
f two  = 10
f four = 40
f n    = n

-- A wrong equation through installed synonyms: `three` is not `two`.
t : f three ≡ 10
t = refl
