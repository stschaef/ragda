{-# OPTIONS --exact-split #-}
module AccExactSplit where

open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

-- Without -Werror the non-exact clause is a benign CoverageNoExactSplit
-- (Coverage.hs:237-239).
and : Bool → Bool → Bool
and true  y = y
and x false = false
and false true = false

_ : and true false ≡ false
_ = refl
