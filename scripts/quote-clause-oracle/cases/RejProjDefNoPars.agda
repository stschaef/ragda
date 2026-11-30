module RejProjDefNoPars where

open import ShowDef
open import Agda.Builtin.Bool

-- AccProjDef without quoteClause's parameter restoration (Quote.hs:212):
-- the patterns are the constructor pattern alone.
module M (n : Nat) where
  record R (A : Set) (B : A → Set) : Set where
    constructor mk
    field
      x : A
      .y : B x
      {z} : Nat

_ : defOf M.R.y ≡ "function (clause n@hrw:(def Agda.Builtin.Nat.Nat []) ∷ A@hrw:(sort (lit 0)) ∷ B@hrw:(pi vrw (var 0 []) _. (sort (lit 0))) ∷ x@vrw:(var 1 []) ∷ y@virw:(var 1 vrw:(var 0 []) ∷ []) ∷ z@hrw:(def Agda.Builtin.Nat.Nat []) ∷ [] | vrw:(con RejProjDefNoPars.M.mk vrw:(var 2) ∷ virw:(var 1) ∷ hrw:(var 0) ∷ []) ∷ [] = (var 1 [])) ∷ []"
_ = refl
