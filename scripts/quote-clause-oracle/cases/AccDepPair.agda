module AccDepPair where

open import ShowDef
open import Agda.Builtin.Bool

data Vec (A : Set) : Nat → Set where
  [] : Vec A zero
  _∷_ : ∀ {n} → A → Vec A n → Vec A (suc n)
f : Σ Nat (Vec Nat) → Nat
f (_ , []) = 0
f (n , (x ∷ _)) = x

_ : defOf f ≡ "function (clause [] | vrw:(con Agda.Builtin.Sigma._,_ vrw:(dot (con Agda.Builtin.Nat.Nat.zero [])) ∷ vrw:(con AccDepPair.Vec.[] []) ∷ []) ∷ [] = (lit nat 0)) ∷ (clause n@hrw:(def Agda.Builtin.Nat.Nat []) ∷ x@vrw:(def Agda.Builtin.Nat.Nat []) ∷ x@vrw:(def AccDepPair.Vec vrw:(def Agda.Builtin.Nat.Nat []) ∷ vrw:(var 1 []) ∷ []) ∷ [] | vrw:(con Agda.Builtin.Sigma._,_ vrw:(con Agda.Builtin.Nat.Nat.suc vrw:(var 2) ∷ []) ∷ vrw:(con AccDepPair.Vec._∷_ hrw:(dot (var 2 [])) ∷ vrw:(var 1) ∷ vrw:(var 0) ∷ []) ∷ []) ∷ [] = (var 1 [])) ∷ []"
_ = refl
