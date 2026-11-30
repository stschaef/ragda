{-# OPTIONS --rewriting #-}
-- Without R the rule is not in force here.
module U where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import F
t : f 0 ≡ 5
t = refl
