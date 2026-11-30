module AccModParamRecons where

-- withReconstructed inside the parameterised module: apply, then reconstruct.
open import ShowDef
open import Agda.Builtin.Bool
data Vec (A : Set) : Nat → Set where
  nil : Vec A 0
  cons : ∀ {n} → A → Vec A n → Vec A (suc n)
macro
  defOfR : Name → Term → TC ⊤
  defOfR x hole = withReconstructed true (getDefinition x) >>= λ d → unify hole (lit (string (showDef d)))
module M (A : Set) (n : Nat) where
  g : A → Vec A n → Vec A (suc n)
  g x xs = cons x xs
  _ : defOfR g ≡ "function (clause x@vrw:(var 1 []) ∷ xs@vrw:(def AccModParamRecons.Vec vrw:(var 2 []) ∷ vrw:(var 1 []) ∷ []) ∷ [] | vrw:(var 1) ∷ vrw:(var 0) ∷ [] = (con AccModParamRecons.Vec.cons hrw:(var 3 []) ∷ hrw:(var 2 []) ∷ vrw:(var 1 []) ∷ vrw:(var 0 []) ∷ [])) ∷ []"
  _ = refl
