module AccNestedAbsurd where

open import ShowDef
open import Agda.Builtin.Bool

data Fin : Nat → Set where
  fz : ∀ {n} → Fin (suc n)
  fs : ∀ {n} → Fin n → Fin (suc n)
f : Fin 1 → Nat
f fz = 0
f (fs ())

_ : defOf f ≡ "function (clause [] | vrw:(con AccNestedAbsurd.Fin.fz hrw:(dot (lit nat 0)) ∷ []) ∷ [] = (lit nat 0)) ∷ (absurd-clause ()@vrw:(def AccNestedAbsurd.Fin vrw:(lit nat 0) ∷ []) ∷ [] | vrw:(con AccNestedAbsurd.Fin.fs hrw:(dot (lit nat 0)) ∷ vrw:(absurd 0) ∷ []) ∷ []) ∷ []"
_ = refl
