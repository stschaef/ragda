module AccModParamRefined where

-- getDefinition from inside the module whose parameter the clauses refine:
-- instantiateDef applies the clauses to n (Apply Clause on a constructor pattern).
open import ShowDef
data Fin : Nat → Set where
  zero : ∀ {n} → Fin (suc n)
  suc  : ∀ {n} → Fin n → Fin (suc n)
module M (n : Nat) where
  g : Fin n → Nat
  g zero = n
  g (suc i) = suc n
  _ : defOf g ≡ "function (clause [] | vrw:(con AccModParamRefined.Fin.zero hrw:(dot (def Agda.Builtin.Nat.suc-0 vrw:(var 0 []) ∷ [])) ∷ []) ∷ [] = (con Agda.Builtin.Nat.Nat.suc vrw:(def Agda.Builtin.Nat.suc-0 vrw:(var 0 []) ∷ []) ∷ [])) ∷ (clause i@vrw:(def AccModParamRefined.Fin vrw:(def Agda.Builtin.Nat.suc-0 vrw:(var 0 []) ∷ []) ∷ []) ∷ [] | vrw:(con AccModParamRefined.Fin.suc hrw:(dot (def Agda.Builtin.Nat.suc-0 vrw:(var 1 []) ∷ [])) ∷ vrw:(var 0) ∷ []) ∷ [] = (con Agda.Builtin.Nat.Nat.suc vrw:(con Agda.Builtin.Nat.Nat.suc vrw:(def Agda.Builtin.Nat.suc-0 vrw:(var 1 []) ∷ []) ∷ []) ∷ [])) ∷ []"
  _ = refl
