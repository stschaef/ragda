module AccEtaRecBody where

open import ShowDef
open import Agda.Builtin.Bool

f : Σ Nat (λ _ → Nat) → Σ Nat (λ _ → Nat)
f p = fst p , snd p

_ : defOf f ≡ "function (clause p@vrw:(def Agda.Builtin.Sigma.Σ hrw:(def Agda.Primitive.lzero []) ∷ hrw:(def Agda.Primitive.lzero []) ∷ vrw:(def Agda.Builtin.Nat.Nat []) ∷ vrw:(lam v _. (def Agda.Builtin.Nat.Nat [])) ∷ []) ∷ [] | vrw:(var 0) ∷ [] = (var 0 [])) ∷ []"
_ = refl
