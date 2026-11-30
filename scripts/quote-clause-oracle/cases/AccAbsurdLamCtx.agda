module AccAbsurdLamCtx where

open import ShowDef
open import Agda.Builtin.Bool

data ⊥ : Set where
f : Nat → ⊥ → Nat
f n = λ ()

_ : defOf f ≡ "function (clause n@vrw:(def Agda.Builtin.Nat.Nat []) ∷ [] | vrw:(var 0) ∷ [] = (pat-lam (absurd-clause ()@vrw:(def AccAbsurdLamCtx.⊥ []) ∷ [] | vrw:(absurd 0) ∷ []) ∷ [] [])) ∷ []"
_ = refl
