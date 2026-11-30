module RejPatLamCtxUnapplied where

open import ShowDef
open import Agda.Builtin.Bool

-- AccPatLamCtx as it would come out if the context were *not* applied away:
-- `n` still bound by each clause and matched by a variable pattern.
g : Nat → Bool → Nat
g n = λ { true → n ; false → zero }

_ : defOf g ≡ "function (clause n@vrw:(def Agda.Builtin.Nat.Nat []) ∷ [] | vrw:(var 0) ∷ [] = (pat-lam (clause n@vrw:(def Agda.Builtin.Nat.Nat []) ∷ [] | vrw:(var 0) ∷ vrw:(con Agda.Builtin.Bool.Bool.true []) ∷ [] = (var 0 [])) ∷ (clause n@vrw:(def Agda.Builtin.Nat.Nat []) ∷ [] | vrw:(var 0) ∷ vrw:(con Agda.Builtin.Bool.Bool.false []) ∷ [] = (con Agda.Builtin.Nat.Nat.zero [])) ∷ [] vrw:(var 0 []) ∷ [])) ∷ []"
_ = refl
