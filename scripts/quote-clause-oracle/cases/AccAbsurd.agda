module AccAbsurd where

open import ShowDef
open import Agda.Builtin.Bool

data ⊥ : Set where
f : ⊥ → Nat
f ()

_ : defOf f ≡ "function (absurd-clause ()@vrw:(def AccAbsurd.⊥ []) ∷ [] | vrw:(absurd 0) ∷ []) ∷ []"
_ = refl
