module RejPatLamOneClause where

open import ShowDef
open import Agda.Builtin.Bool

-- AccPatLamBool claiming the lambda has only its first clause.
f : Bool → Bool
f = λ { true → false ; false → true }

_ : defOf f ≡ "function (clause [] | [] = (pat-lam (clause [] | vrw:(con Agda.Builtin.Bool.Bool.true []) ∷ [] = (con Agda.Builtin.Bool.Bool.false [])) ∷ [] [])) ∷ []"
_ = refl
