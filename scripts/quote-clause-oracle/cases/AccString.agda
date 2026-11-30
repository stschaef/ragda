module AccString where

open import ShowDef
open import Agda.Builtin.Bool

f : String → Nat
f "a" = 1
f _   = 0

_ : defOf f ≡ "function (clause [] | vrw:(lit string \"a\") ∷ [] = (lit nat 1)) ∷ (clause x@vrw:(def Agda.Builtin.String.String []) ∷ [] | vrw:(var 0) ∷ [] = (lit nat 0)) ∷ []"
_ = refl
