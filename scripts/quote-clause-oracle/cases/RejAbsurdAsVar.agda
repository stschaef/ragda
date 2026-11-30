module RejAbsurdAsVar where

open import ShowDef
open import Agda.Builtin.Bool

data ⊥ : Set where
f : ⊥ → Nat
f ()

-- Absurd origin lost: the user-written () quoted as var 0.
_ : defOf f ≡ "function (absurd-clause ()@vrw:(def RejAbsurdAsVar.⊥ []) ∷ [] | vrw:(var 0) ∷ []) ∷ []"
_ = refl
