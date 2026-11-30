module AccPatLamModRefined where

-- As AccPatLamRefined, with module parameters as the context, quoted from
-- inside the module; j stays a variable in the middle of the telescope.
open import ShowDef
data Fin : Nat → Set where
  zero : ∀ {n} → Fin (suc n)
  suc  : ∀ {n} → Fin n → Fin (suc n)
module _ (n : Nat) (m : Nat) (j : Fin m) where
  plam : Fin n → Fin m
  plam = λ { zero → j ; (suc i) → j }
  _ : defOf plam ≡ "function (clause [] | [] = (pat-lam (clause [] | vrw:(con AccPatLamModRefined.Fin.zero hrw:(dot (def Agda.Builtin.Nat.suc-0 vrw:(var 2 []) ∷ [])) ∷ []) ∷ [] = (var 0 [])) ∷ (clause i@vrw:(def AccPatLamModRefined.Fin vrw:(def Agda.Builtin.Nat.suc-0 vrw:(var 2 []) ∷ []) ∷ []) ∷ [] | vrw:(con AccPatLamModRefined.Fin.suc hrw:(dot (def Agda.Builtin.Nat.suc-0 vrw:(var 3 []) ∷ [])) ∷ vrw:(var 0) ∷ []) ∷ [] = (var 1 [])) ∷ [] [])) ∷ []"
  _ = refl
