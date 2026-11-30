module AccPatLamDep where

open import ShowDef
open import Agda.Builtin.Bool

-- Two lifted variables, the second's type depending on the first.
k : (A : Set) → A → Bool → A
k A a = λ { true → a ; false → a }

_ : defOf k ≡ "function (clause A@vrw:(sort (lit 0)) ∷ a@vrw:(var 0 []) ∷ [] | vrw:(var 1) ∷ vrw:(var 0) ∷ [] = (pat-lam (clause [] | vrw:(con Agda.Builtin.Bool.Bool.true []) ∷ [] = (var 0 [])) ∷ (clause [] | vrw:(con Agda.Builtin.Bool.Bool.false []) ∷ [] = (var 0 [])) ∷ [] [])) ∷ []"
_ = refl

p : Nat → Σ Nat (λ _ → Nat) → Nat
p a = λ { (x , y) → x }

_ : defOf p ≡ "function (clause a@vrw:(def Agda.Builtin.Nat.Nat []) ∷ [] | vrw:(var 0) ∷ [] = (pat-lam (clause x@vrw:(def Agda.Builtin.Nat.Nat []) ∷ y@vrw:(def Agda.Builtin.Nat.Nat []) ∷ [] | vrw:(con Agda.Builtin.Sigma._,_ vrw:(var 1) ∷ vrw:(var 0) ∷ []) ∷ [] = (var 1 [])) ∷ [] [])) ∷ []"
_ = refl
