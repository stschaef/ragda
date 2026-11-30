module AccAbsurdLamBody where

open import ShowDef
open import Agda.Builtin.Bool

data ⊥ : Set where
f : ⊥ → Nat
f = λ ()

_ : defOf f ≡ "function (clause [] | [] = (pat-lam (absurd-clause ()@vrw:(def AccAbsurdLamBody.⊥ []) ∷ [] | vrw:(absurd 0) ∷ []) ∷ [] [])) ∷ []"
_ = refl
