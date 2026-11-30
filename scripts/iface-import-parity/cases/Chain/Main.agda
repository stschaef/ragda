module Main where
open import B

xs : List Nat
xs = 1 ∷ 2 ∷ 3 ∷ []

t : length (map suc xs) ≡ 3
t = refl

u : length (map suc xs) ≡ length xs
u = map-length suc xs
