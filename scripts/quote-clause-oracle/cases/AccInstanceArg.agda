module AccInstanceArg where

open import ShowDef
open import Agda.Builtin.Bool

f : {{A : Set}} → Nat
f = 0

_ : defOf f ≡ "function (clause A@irw:(sort (lit 0)) ∷ [] | irw:(var 0) ∷ [] = (lit nat 0)) ∷ []"
_ = refl
