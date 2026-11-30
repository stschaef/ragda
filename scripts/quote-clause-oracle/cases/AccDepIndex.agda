module AccDepIndex where

open import ShowDef
open import Agda.Builtin.Bool

data Vec (A : Set) : Nat → Set where
  [] : Vec A zero
  _∷_ : ∀ {n} → A → Vec A n → Vec A (suc n)
f : ∀ {A n} → Vec A (suc n) → A
f (x ∷ _) = x

_ : defOf f ≡ "function (clause A@hrw:(sort (lit 0)) ∷ n@hrw:(def Agda.Builtin.Nat.Nat []) ∷ x@vrw:(var 1 []) ∷ x@vrw:(def AccDepIndex.Vec vrw:(var 2 []) ∷ vrw:(var 1 []) ∷ []) ∷ [] | hrw:(var 3) ∷ hrw:(var 2) ∷ vrw:(con AccDepIndex.Vec._∷_ hrw:(dot (var 2 [])) ∷ vrw:(var 1) ∷ vrw:(var 0) ∷ []) ∷ [] = (var 1 [])) ∷ []"
_ = refl
