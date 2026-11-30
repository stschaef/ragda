module AccPatLamExtraArg where

open import ShowDef
open import Agda.Builtin.Bool

-- The lambda is lifted over `n b` and then applied to `b` once more:
-- `splitAt 2 ts` leaves `[var 0]` as the pat-lam's own argument list, and
-- the substituted `n` is `var 1` in the clause bodies.
h : Nat → Bool → Nat
h n b = let f : Bool → Nat
            f = λ { true → n ; false → suc n }
        in f b

_ : defOf h ≡ "function (clause n@vrw:(def Agda.Builtin.Nat.Nat []) ∷ b@vrw:(def Agda.Builtin.Bool.Bool []) ∷ [] | vrw:(var 1) ∷ vrw:(var 0) ∷ [] = (pat-lam (clause [] | vrw:(con Agda.Builtin.Bool.Bool.true []) ∷ [] = (var 1 [])) ∷ (clause [] | vrw:(con Agda.Builtin.Bool.Bool.false []) ∷ [] = (con Agda.Builtin.Nat.Nat.suc vrw:(var 1 []) ∷ [])) ∷ [] vrw:(var 0 []) ∷ [])) ∷ []"
_ = refl
