module AccPatLamRefined where

-- The lambda's context variable n is refined by the match on Fin n: the
-- forced argument of zero/suc makes n the binding site, a constructor pattern
-- suc n', which Apply Clause takes apart with the data projection suc-0.
open import ShowDef
data Fin : Nat → Set where
  zero : ∀ {n} → Fin (suc n)
  suc  : ∀ {n} → Fin n → Fin (suc n)
h : (n : Nat) → Fin n → Nat
h n = λ { zero → n ; (suc i) → suc n }
_ : defOf h ≡ "function (clause n@vrw:(def Agda.Builtin.Nat.Nat []) ∷ [] | vrw:(var 0) ∷ [] = (pat-lam (clause [] | vrw:(con AccPatLamRefined.Fin.zero hrw:(dot (def Agda.Builtin.Nat.suc-0 vrw:(var 0 []) ∷ [])) ∷ []) ∷ [] = (con Agda.Builtin.Nat.Nat.suc vrw:(def Agda.Builtin.Nat.suc-0 vrw:(var 0 []) ∷ []) ∷ [])) ∷ (clause i@vrw:(def AccPatLamRefined.Fin vrw:(def Agda.Builtin.Nat.suc-0 vrw:(var 0 []) ∷ []) ∷ []) ∷ [] | vrw:(con AccPatLamRefined.Fin.suc hrw:(dot (def Agda.Builtin.Nat.suc-0 vrw:(var 1 []) ∷ [])) ∷ vrw:(var 0) ∷ []) ∷ [] = (con Agda.Builtin.Nat.Nat.suc vrw:(con Agda.Builtin.Nat.Nat.suc vrw:(def Agda.Builtin.Nat.suc-0 vrw:(var 1 []) ∷ []) ∷ []) ∷ [])) ∷ [] [])) ∷ []"
_ = refl
