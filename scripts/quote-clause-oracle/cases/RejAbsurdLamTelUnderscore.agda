module RejAbsurdLamTelUnderscore where

open import ShowDef
open import Agda.Builtin.Bool

data ⊥ : Set where
f : ⊥ → Nat
f = λ ()

-- An absurd lambda's clause telescope entry is named ().
_ : defOf f ≡ "function (clause [] | [] = (pat-lam (absurd-clause _@vrw:(def RejAbsurdLamTelUnderscore.⊥ []) ∷ [] | vrw:(absurd 0) ∷ []) ∷ [] [])) ∷ []"
_ = refl
