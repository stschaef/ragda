module Main where
open import B

x : double 2 ≡ 4
x = refl

module N = M 3

y : N.addk 1 ≡ 4
y = refl
