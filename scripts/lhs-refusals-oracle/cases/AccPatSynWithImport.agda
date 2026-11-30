module AccPatSynWithImport where

-- A synonym defined in an imported module, used in a pattern, in a
-- with-clause pattern, and in an expression.

open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality
open import PatSynLib

isTwo : Nat → Bool
isTwo n with n
... | two = true
... | _   = false

t1 : isTwo 2 ≡ true
t1 = refl

t2 : isTwo 4 ≡ false
t2 = refl

pred2 : Nat → Nat
pred2 (ss n) = n
pred2 _ = 0

t3 : pred2 (ss 6) ≡ 6
t3 = refl
