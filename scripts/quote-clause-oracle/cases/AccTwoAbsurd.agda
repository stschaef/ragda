module AccTwoAbsurd where

open import ShowDef
open import Agda.Builtin.Bool

data ⊥ : Set where
f : ⊥ → ⊥ → Nat
f () ()

_ : defOf f ≡ "function (absurd-clause ()@vrw:(def AccTwoAbsurd.⊥ []) ∷ ()@vrw:(def AccTwoAbsurd.⊥ []) ∷ [] | vrw:(absurd 1) ∷ vrw:(absurd 0) ∷ []) ∷ []"
_ = refl
