module AccRecordPat where

open import ShowDef
open import Agda.Builtin.Bool

f : Σ Nat (λ _ → Nat) → Nat
f (x , y) = y

_ : defOf f ≡ "function (clause x@vrw:(def Agda.Builtin.Nat.Nat []) ∷ y@vrw:(def Agda.Builtin.Nat.Nat []) ∷ [] | vrw:(con Agda.Builtin.Sigma._,_ vrw:(var 1) ∷ vrw:(var 0) ∷ []) ∷ [] = (var 0 [])) ∷ []"
_ = refl
