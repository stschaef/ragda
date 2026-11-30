module AccWildNamed where

open import ShowDef
open import Agda.Builtin.Bool

f : (n m : Nat) → Nat
f n _ = n

_ : defOf f ≡ "function (clause n@vrw:(def Agda.Builtin.Nat.Nat []) ∷ m@vrw:(def Agda.Builtin.Nat.Nat []) ∷ [] | vrw:(var 1) ∷ vrw:(var 0) ∷ [] = (var 1 [])) ∷ []"
_ = refl
