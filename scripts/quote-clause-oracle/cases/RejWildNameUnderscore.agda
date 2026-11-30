module RejWildNameUnderscore where

open import ShowDef
open import Agda.Builtin.Bool

f : Bool → Bool → Bool
f true  y = y
f false _ = false

-- A wildcard's telescope entry is x (issue 1848), not _.
_ : defOf f ≡ "function (clause y@vrw:(def Agda.Builtin.Bool.Bool []) ∷ [] | vrw:(con Agda.Builtin.Bool.Bool.true []) ∷ vrw:(var 0) ∷ [] = (var 0 [])) ∷ (clause _@vrw:(def Agda.Builtin.Bool.Bool []) ∷ [] | vrw:(con Agda.Builtin.Bool.Bool.false []) ∷ vrw:(var 0) ∷ [] = (con Agda.Builtin.Bool.Bool.false [])) ∷ []"
_ = refl
