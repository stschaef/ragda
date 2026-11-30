module AccIrrExtLamDef where
open import Agda.Builtin.Nat
ap : (Nat → Nat) → Nat → Nat
ap f x = f x
postulate .a : Nat
.f : Nat → Nat
f = λ { zero → a ; (suc n) → n }
