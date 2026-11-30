module Main where
open import B

t1 : (3 == 3) ≡ true
t1 = refl

t2 : (true == false) ≡ false
t2 = refl
