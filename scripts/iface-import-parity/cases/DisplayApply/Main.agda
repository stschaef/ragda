module Main where
open import B

-- A wrong equation over a module application's copy: the error message
-- prints the copy through its display form, which must have travelled.
t : NatOps.sq 3 ≡ 7
t = refl
