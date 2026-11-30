module AccPatLamDot where

open import ShowDef
open import Agda.Builtin.Bool

-- Dot patterns mentioning the lifted context: `rhoP` substitutes `n` into
-- them (`dot (var 0)` in the first clause, `dot (var 1)` under `i`).
data Fin : Nat → Set where
  fz : ∀ {n} → Fin (suc n)
  fs : ∀ {n} → Fin n → Fin (suc n)

d : (n : Nat) → Fin (suc n) → Nat
d n = λ { fz → n ; (fs i) → zero }

_ : defOf d ≡ "function (clause n@vrw:(def Agda.Builtin.Nat.Nat []) ∷ [] | vrw:(var 0) ∷ [] = (pat-lam (clause [] | vrw:(con AccPatLamDot.Fin.fz hrw:(dot (var 0 [])) ∷ []) ∷ [] = (var 0 [])) ∷ (clause i@vrw:(def AccPatLamDot.Fin vrw:(var 0 []) ∷ []) ∷ [] | vrw:(con AccPatLamDot.Fin.fs hrw:(dot (var 1 [])) ∷ vrw:(var 0) ∷ []) ∷ [] = (con Agda.Builtin.Nat.Nat.zero [])) ∷ [] [])) ∷ []"
_ = refl
