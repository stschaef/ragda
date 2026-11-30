module Main where

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import Lib

-- #3012: the missing projection of an imported partial copattern
-- definition is stuck, not an internal error.
ex : R.b r ≡ R.b r
ex = refl

ex2 : R.a r ≡ 0
ex2 = refl
