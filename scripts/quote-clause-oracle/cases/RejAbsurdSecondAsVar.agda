module RejAbsurdSecondAsVar where

open import ShowDef
open import Agda.Builtin.Bool

data ⊥ : Set where
f : Nat → ⊥ → Nat
f n ()

-- Absurd origin lost on the second argument.
_ : defOf f ≡ "function (absurd-clause n@vrw:(def Agda.Builtin.Nat.Nat []) ∷ ()@vrw:(def RejAbsurdSecondAsVar.⊥ []) ∷ [] | vrw:(var 1) ∷ vrw:(var 0) ∷ []) ∷ []"
_ = refl
