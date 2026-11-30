module RejLitNatPattern where

open import ShowDef
open import Agda.Builtin.Bool

f : Nat → Nat
f 3 = 1
f _ = 0

-- A Nat literal pattern is stored expanded (expandLitPattern).
_ : defOf f ≡ "function (clause [] | vrw:(lit nat 3) ∷ [] = (lit nat 1)) ∷ (clause x@vrw:(def Agda.Builtin.Nat.Nat []) ∷ [] | vrw:(var 0) ∷ [] = (lit nat 0)) ∷ []"
_ = refl
