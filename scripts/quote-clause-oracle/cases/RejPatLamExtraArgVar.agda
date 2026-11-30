module RejPatLamExtraArgVar where

open import ShowDef
open import Agda.Builtin.Bool

-- AccPatLamExtraArg with the substituted `n` at the wrong index (`var 0`,
-- i.e. `b`), what a substitution that forgot to raise past nothing — or
-- picked the wrong end of the context — would produce.
h : Nat → Bool → Nat
h n b = let f : Bool → Nat
            f = λ { true → n ; false → suc n }
        in f b

_ : defOf h ≡ "function (clause n@vrw:(def Agda.Builtin.Nat.Nat []) ∷ b@vrw:(def Agda.Builtin.Bool.Bool []) ∷ [] | vrw:(var 1) ∷ vrw:(var 0) ∷ [] = (pat-lam (clause [] | vrw:(con Agda.Builtin.Bool.Bool.true []) ∷ [] = (var 0 [])) ∷ (clause [] | vrw:(con Agda.Builtin.Bool.Bool.false []) ∷ [] = (con Agda.Builtin.Nat.Nat.suc vrw:(var 0 []) ∷ [])) ∷ [] vrw:(var 0 []) ∷ [])) ∷ []"
_ = refl
