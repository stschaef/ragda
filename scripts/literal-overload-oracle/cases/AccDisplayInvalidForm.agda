-- A DISPLAY form the type checker cannot use (a lambda on the right) is
-- only the InvalidDisplayForm warning; agda exits 0.
module AccDisplayInvalidForm where
open import Agda.Builtin.Nat

f : Nat → Nat
f n = n

{-# DISPLAY f n = λ x → n #-}

g : Nat
g = f zero
