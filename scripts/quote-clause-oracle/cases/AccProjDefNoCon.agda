module AccProjDefNoCon where

open import ShowDef
open import Agda.Builtin.Bool

-- A record with no parameters and no named constructor, last field.
record P : Set where
  field
    a b : Nat

_ : defOf P.b ≡ "function (clause a@vrw:(def Agda.Builtin.Nat.Nat []) ∷ b@vrw:(def Agda.Builtin.Nat.Nat []) ∷ [] | vrw:(con AccProjDefNoCon.P.constructor vrw:(var 1) ∷ vrw:(var 0) ∷ []) ∷ [] = (var 0 [])) ∷ []"
_ = refl
