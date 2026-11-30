module AccForced where

open import ShowDef
open import Agda.Builtin.Bool

data Fin : Nat → Set where
  fz : ∀ {n} → Fin (suc n)
  fs : ∀ {n} → Fin n → Fin (suc n)
f : ∀ {n} → Fin n → Nat
f fz = 0
f (fs i) = suc (f i)

_ : defOf f ≡ "function (clause n@hrw:(def Agda.Builtin.Nat.Nat []) ∷ [] | hrw:(con Agda.Builtin.Nat.Nat.suc vrw:(var 0) ∷ []) ∷ vrw:(con AccForced.Fin.fz hrw:(dot (var 0 [])) ∷ []) ∷ [] = (lit nat 0)) ∷ (clause n@hrw:(def Agda.Builtin.Nat.Nat []) ∷ i@vrw:(def AccForced.Fin vrw:(var 0 []) ∷ []) ∷ [] | hrw:(con Agda.Builtin.Nat.Nat.suc vrw:(var 1) ∷ []) ∷ vrw:(con AccForced.Fin.fs hrw:(dot (var 1 [])) ∷ vrw:(var 0) ∷ []) ∷ [] = (con Agda.Builtin.Nat.Nat.suc vrw:(def AccForced.f hrw:(var 1 []) ∷ vrw:(var 0 []) ∷ []) ∷ [])) ∷ []"
_ = refl
