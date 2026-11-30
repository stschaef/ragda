module AccConst where

open import ShowDef
open import Agda.Builtin.Bool

f : Nat
f = 3

_ : defOf f ≡ "function (clause [] | [] = (lit nat 3)) ∷ []"
_ = refl
