module RejAbsurdLamAsDef where

open import ShowDef
open import Agda.Builtin.Bool

data ⊥ : Set where
f : ⊥ → Nat
f = λ ()

-- An absurd lambda is quoted as pat-lam, not as a def.
_ : defOf f ≡ "function (clause [] | [] = (def RejAbsurdLamAsDef..absurdlambda [])) ∷ []"
_ = refl
