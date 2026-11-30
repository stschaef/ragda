module AccAbsurdSecond where

open import ShowDef
open import Agda.Builtin.Bool

data ⊥ : Set where
f : Nat → ⊥ → Nat
f n ()

_ : defOf f ≡ "function (absurd-clause n@vrw:(def Agda.Builtin.Nat.Nat []) ∷ ()@vrw:(def AccAbsurdSecond.⊥ []) ∷ [] | vrw:(var 1) ∷ vrw:(absurd 0) ∷ []) ∷ []"
_ = refl
