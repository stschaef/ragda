module AccConImplicit where

open import ShowDef
open import Agda.Builtin.Bool

data Vec (A : Set) : Nat → Set where
  [] : Vec A zero
  _∷_ : ∀ {n} → A → Vec A n → Vec A (suc n)
f : ∀ {A n} → Vec A n → Nat
f [] = 0
f (_∷_ {k} x xs) = k

_ : defOf f ≡ "function (clause A@hrw:(sort (lit 0)) ∷ [] | hrw:(var 0) ∷ hrw:(dot (con Agda.Builtin.Nat.Nat.zero [])) ∷ vrw:(con AccConImplicit.Vec.[] []) ∷ [] = (lit nat 0)) ∷ (clause A@hrw:(sort (lit 0)) ∷ k@hrw:(def Agda.Builtin.Nat.Nat []) ∷ x@vrw:(var 1 []) ∷ xs@vrw:(def AccConImplicit.Vec vrw:(var 2 []) ∷ vrw:(var 1 []) ∷ []) ∷ [] | hrw:(var 3) ∷ hrw:(con Agda.Builtin.Nat.Nat.suc vrw:(var 2) ∷ []) ∷ vrw:(con AccConImplicit.Vec._∷_ hrw:(dot (var 2 [])) ∷ vrw:(var 1) ∷ vrw:(var 0) ∷ []) ∷ [] = (var 2 [])) ∷ []"
_ = refl
