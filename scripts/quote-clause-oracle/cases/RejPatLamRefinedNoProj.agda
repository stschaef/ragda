module RejPatLamRefinedNoProj where

-- AccPatLamRefined with the refined parameter left as the bare variable: no
-- data projection applied.  Must not be provable.
open import ShowDef
data Fin : Nat → Set where
  zero : ∀ {n} → Fin (suc n)
  suc  : ∀ {n} → Fin n → Fin (suc n)
h : (n : Nat) → Fin n → Nat
h n = λ { zero → n ; (suc i) → suc n }
_ : defOf h ≡ "function (clause n@vrw:(def Agda.Builtin.Nat.Nat []) ∷ [] | vrw:(var 0) ∷ [] = (pat-lam (clause [] | vrw:(con RejPatLamRefinedNoProj.Fin.zero hrw:(dot (var 0 [])) ∷ []) ∷ [] = (con Agda.Builtin.Nat.Nat.suc vrw:(var 0 []) ∷ [])) ∷ (clause i@vrw:(def RejPatLamRefinedNoProj.Fin vrw:(var 0 []) ∷ []) ∷ [] | vrw:(con RejPatLamRefinedNoProj.Fin.suc hrw:(dot (var 1 [])) ∷ vrw:(var 0) ∷ []) ∷ [] = (con Agda.Builtin.Nat.Nat.suc vrw:(con Agda.Builtin.Nat.Nat.suc vrw:(var 1 []) ∷ []) ∷ [])) ∷ [] [])) ∷ []"
_ = refl
