module AccPatLamModParam where

open import ShowDef
open import Agda.Builtin.Bool

-- A module parameter is part of the lifted context; the second clause keeps
-- its own pattern variable `j`.
module _ (k : Nat) where
  m : Nat → Nat
  m = λ { zero → k ; (suc j) → j }

_ : defOf m ≡ "function (clause k@vrw:(def Agda.Builtin.Nat.Nat []) ∷ [] | vrw:(var 0) ∷ [] = (pat-lam (clause [] | vrw:(con Agda.Builtin.Nat.Nat.zero []) ∷ [] = (var 0 [])) ∷ (clause j@vrw:(def Agda.Builtin.Nat.Nat []) ∷ [] | vrw:(con Agda.Builtin.Nat.Nat.suc vrw:(var 0) ∷ []) ∷ [] = (var 0 [])) ∷ [] [])) ∷ []"
_ = refl
