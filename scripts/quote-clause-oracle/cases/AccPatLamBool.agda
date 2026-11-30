module AccPatLamBool where

open import ShowDef
open import Agda.Builtin.Bool

-- A closed pattern-matching lambda: `pat-lam` with its clauses in source
-- order and no arguments (Quote.hs's ExtLamInfo arm, n = 0).
f : Bool → Bool
f = λ { true → false ; false → true }

_ : defOf f ≡ "function (clause [] | [] = (pat-lam (clause [] | vrw:(con Agda.Builtin.Bool.Bool.true []) ∷ [] = (con Agda.Builtin.Bool.Bool.false [])) ∷ (clause [] | vrw:(con Agda.Builtin.Bool.Bool.false []) ∷ [] = (con Agda.Builtin.Bool.Bool.true [])) ∷ [] [])) ∷ []"
_ = refl
