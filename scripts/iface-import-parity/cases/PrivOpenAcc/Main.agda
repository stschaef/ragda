-- M opens N privately and re-exports nothing of it; importing N itself is
-- what makes nval usable.  Accepted cold and warm.
module Main where
open import M
open import N

x : Nat
x = nval

y : Nat
y = mval
