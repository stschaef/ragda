module RejNestedAbsurdAsVar where

open import ShowDef
open import Agda.Builtin.Bool

data Fin : Nat → Set where
  fz : ∀ {n} → Fin (suc n)
  fs : ∀ {n} → Fin n → Fin (suc n)
f : Fin 1 → Nat
f fz = 0
f (fs ())

-- Absurd origin lost under a constructor pattern.
_ : defOf f ≡ "function (clause [] | vrw:(con RejNestedAbsurdAsVar.Fin.fz hrw:(dot (lit nat 0)) ∷ []) ∷ [] = (lit nat 0)) ∷ (absurd-clause ()@vrw:(def RejNestedAbsurdAsVar.Fin vrw:(lit nat 0) ∷ []) ∷ [] | vrw:(con RejNestedAbsurdAsVar.Fin.fs hrw:(dot (lit nat 0)) ∷ vrw:(var 0) ∷ []) ∷ []) ∷ []"
_ = refl
