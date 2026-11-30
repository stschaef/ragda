module AccCharPat where

open import ShowDef
open import Agda.Builtin.Bool

open import Agda.Builtin.Char
f : Char → Nat
f 'a' = 1
f _ = 0

_ : defOf f ≡ "function (clause [] | vrw:(lit char 'a') ∷ [] = (lit nat 1)) ∷ (clause x@vrw:(def Agda.Builtin.Char.Char []) ∷ [] | vrw:(var 0) ∷ [] = (lit nat 0)) ∷ []"
_ = refl
