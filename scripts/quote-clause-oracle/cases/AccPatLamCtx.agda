module AccPatLamCtx where

open import ShowDef
open import Agda.Builtin.Bool

-- The lambda-lifted context (`n`) is applied away (`cl `apply` pars`): the
-- quoted clauses have an empty telescope and the body's `n` is `var 0`, a
-- variable of the *enclosing* clause.
g : Nat → Bool → Nat
g n = λ { true → n ; false → zero }

_ : defOf g ≡ "function (clause n@vrw:(def Agda.Builtin.Nat.Nat []) ∷ [] | vrw:(var 0) ∷ [] = (pat-lam (clause [] | vrw:(con Agda.Builtin.Bool.Bool.true []) ∷ [] = (var 0 [])) ∷ (clause [] | vrw:(con Agda.Builtin.Bool.Bool.false []) ∷ [] = (con Agda.Builtin.Nat.Nat.zero [])) ∷ [] [])) ∷ []"
_ = refl
