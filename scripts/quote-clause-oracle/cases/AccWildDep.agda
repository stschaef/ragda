module AccWildDep where

open import ShowDef
open import Agda.Builtin.Bool

f : (n : Nat) → Nat
f _ = 0

_ : defOf f ≡ "function (clause n@vrw:(def Agda.Builtin.Nat.Nat []) ∷ [] | vrw:(var 0) ∷ [] = (lit nat 0)) ∷ []"
_ = refl
