module RejProjDefBody where

open import ShowDef
open import Agda.Builtin.Bool

-- AccProjDef with the body counted from the front of the fields
-- (var (size ftel1)) instead of `var (size ftel2)` (Rules/Record.hs:556).
module M (n : Nat) where
  record R (A : Set) (B : A → Set) : Set where
    constructor mk
    field
      x : A
      .y : B x
      {z} : Nat

_ : defOf M.R.z ≡ "function (clause n@hrw:(def Agda.Builtin.Nat.Nat []) ∷ A@hrw:(sort (lit 0)) ∷ B@hrw:(pi vrw (var 0 []) _. (sort (lit 0))) ∷ x@vrw:(var 1 []) ∷ y@virw:(var 1 vrw:(var 0 []) ∷ []) ∷ z@hrw:(def Agda.Builtin.Nat.Nat []) ∷ [] | hrw:(var 5) ∷ hrw:(var 4) ∷ hrw:(var 3) ∷ vrw:(con RejProjDefBody.M.mk vrw:(var 2) ∷ virw:(var 1) ∷ hrw:(var 0) ∷ []) ∷ [] = (var 2 [])) ∷ []"
_ = refl
