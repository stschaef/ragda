module AccProjDef where

open import ShowDef
open import Agda.Builtin.Bool

-- A proper projection's clause `p (c xs) = x_i` over the record module's
-- parameters (hidden) and the fields, the parameters restored as variable
-- patterns (Rules/Record.hs:540, Quote.hs:212): module parameter, record
-- parameters, an irrelevant field (body under dontCare, quoted as the
-- variable) and a hidden field.
module M (n : Nat) where
  record R (A : Set) (B : A → Set) : Set where
    constructor mk
    field
      x : A
      .y : B x
      {z} : Nat

_ : defOf M.R.y ≡ "function (clause n@hrw:(def Agda.Builtin.Nat.Nat []) ∷ A@hrw:(sort (lit 0)) ∷ B@hrw:(pi vrw (var 0 []) _. (sort (lit 0))) ∷ x@vrw:(var 1 []) ∷ y@virw:(var 1 vrw:(var 0 []) ∷ []) ∷ z@hrw:(def Agda.Builtin.Nat.Nat []) ∷ [] | hrw:(var 5) ∷ hrw:(var 4) ∷ hrw:(var 3) ∷ vrw:(con AccProjDef.M.mk vrw:(var 2) ∷ virw:(var 1) ∷ hrw:(var 0) ∷ []) ∷ [] = (var 1 [])) ∷ []"
_ = refl
