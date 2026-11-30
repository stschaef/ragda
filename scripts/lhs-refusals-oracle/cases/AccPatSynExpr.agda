module AccPatSynExpr where

-- Pattern synonyms in expressions: substitution, lambda-lifting of the
-- parameters a use leaves out, and a synonym whose definition uses another.

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

pattern two = suc (suc zero)
pattern ss n = suc (suc n)
pattern four = ss two

t1 : two ≡ 2
t1 = refl

t2 : ss 3 ≡ 5
t2 = refl

addTwo : Nat → Nat
addTwo = ss

t3 : addTwo 1 ≡ 3
t3 = refl

t4 : four ≡ 4
t4 = refl
