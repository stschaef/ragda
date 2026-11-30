module RejRelExtLamDef where
open import Agda.Builtin.Nat
ap : (Nat → Nat) → Nat → Nat
ap f x = f x
postulate .a : Nat
k : Nat
k = ap (λ { zero → a ; (suc m) → m }) 3
