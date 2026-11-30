module RejPatSynExprWrong where

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

pattern ss n = suc (suc n)

t : ss 3 ≡ 4
t = refl
