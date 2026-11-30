module AccCatchall where

open import ShowDef
open import Agda.Builtin.Bool

f : Nat → Nat → Nat
f zero zero = 0
f _ _ = 1

_ : defOf f ≡ "function (clause [] | vrw:(con Agda.Builtin.Nat.Nat.zero []) ∷ vrw:(con Agda.Builtin.Nat.Nat.zero []) ∷ [] = (lit nat 0)) ∷ (clause x@vrw:(def Agda.Builtin.Nat.Nat []) ∷ x@vrw:(def Agda.Builtin.Nat.Nat []) ∷ [] | vrw:(var 1) ∷ vrw:(var 0) ∷ [] = (lit nat 1)) ∷ []"
_ = refl
