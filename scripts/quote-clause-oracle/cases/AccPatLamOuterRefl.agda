module AccPatLamOuterRefl where

-- The enclosing clause refined m to suc n; the lambda then refines n.
open import ShowDef
data Fin : Nat → Set where
  zero : ∀ {n} → Fin (suc n)
  suc  : ∀ {n} → Fin n → Fin (suc n)
r : (n m : Nat) (j : Fin m) → m ≡ suc n → Fin n → Fin m
r n m j refl = λ { zero → j ; (suc i) → suc (suc i) }
_ : defOf r ≡ "function (clause n@vrw:(def Agda.Builtin.Nat.Nat []) ∷ j@vrw:(def AccPatLamOuterRefl.Fin vrw:(con Agda.Builtin.Nat.Nat.suc vrw:(var 0 []) ∷ []) ∷ []) ∷ [] | vrw:(var 1) ∷ vrw:(dot (con Agda.Builtin.Nat.Nat.suc vrw:(var 1 []) ∷ [])) ∷ vrw:(var 0) ∷ vrw:(con Agda.Builtin.Equality._≡_.refl []) ∷ [] = (pat-lam (clause [] | vrw:(con AccPatLamOuterRefl.Fin.zero hrw:(dot (def Agda.Builtin.Nat.suc-0 vrw:(var 1 []) ∷ [])) ∷ []) ∷ [] = (var 0 [])) ∷ (clause i@vrw:(def AccPatLamOuterRefl.Fin vrw:(def Agda.Builtin.Nat.suc-0 vrw:(var 1 []) ∷ []) ∷ []) ∷ [] | vrw:(con AccPatLamOuterRefl.Fin.suc hrw:(dot (def Agda.Builtin.Nat.suc-0 vrw:(var 2 []) ∷ [])) ∷ vrw:(var 0) ∷ []) ∷ [] = (con AccPatLamOuterRefl.Fin.suc hrw:(con Agda.Builtin.Nat.Nat.suc vrw:(def Agda.Builtin.Nat.suc-0 vrw:(var 2 []) ∷ []) ∷ []) ∷ vrw:(con AccPatLamOuterRefl.Fin.suc hrw:(def Agda.Builtin.Nat.suc-0 vrw:(var 2 []) ∷ []) ∷ vrw:(var 0 []) ∷ []) ∷ [])) ∷ [] [])) ∷ []"
_ = refl
