module AccIrrExtLamArgDef where
open import Agda.Builtin.Nat
ap : (Nat → Nat) → Nat → Nat
ap f x = f x
postulate .a : Nat
postulate F : .Nat → Set
k : Set
k = F (ap (λ { zero → a ; (suc m) → m }) 3)
