module RejPatLamSwapped where

open import ShowDef
open import Agda.Builtin.Bool

-- AccPatLamBool with the two clauses in the wrong order.
f : Bool → Bool
f = λ { true → false ; false → true }

_ : defOf f ≡ "function (clause [] | [] = (pat-lam (clause [] | vrw:(con Agda.Builtin.Bool.Bool.false []) ∷ [] = (con Agda.Builtin.Bool.Bool.true [])) ∷ (clause [] | vrw:(con Agda.Builtin.Bool.Bool.true []) ∷ [] = (con Agda.Builtin.Bool.Bool.false [])) ∷ [] [])) ∷ []"
_ = refl
