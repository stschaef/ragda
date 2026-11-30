module Main where
open import B

-- A wrong equation: must be rejected whether `B` is checked or installed.
x : double 2 ≡ 5
x = refl
