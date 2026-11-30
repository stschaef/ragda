module AccHiddenLam where

open import ShowDef
open import Agda.Builtin.Bool

f : Nat → {A : Set} → A → A
f n = λ x → x

_ : defOf f ≡ "function (clause n@vrw:(def Agda.Builtin.Nat.Nat []) ∷ A@hrw:(sort (lit 0)) ∷ [] | vrw:(var 1) ∷ hrw:(var 0) ∷ [] = (lam v x. (var 0 []))) ∷ []"
_ = refl
