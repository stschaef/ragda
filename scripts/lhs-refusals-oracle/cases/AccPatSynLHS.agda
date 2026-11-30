module AccPatSynLHS where

open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

pattern two = suc (suc zero)
pattern ss n = suc (suc n)

isTwo : Nat → Bool
isTwo two = true
isTwo _   = false

t1 : isTwo 2 ≡ true
t1 = refl

t2 : isTwo 3 ≡ false
t2 = refl

pred2 : Nat → Nat
pred2 (ss n) = n
pred2 _      = 0

t3 : pred2 5 ≡ 3
t3 = refl

t4 : pred2 1 ≡ 0
t4 = refl
