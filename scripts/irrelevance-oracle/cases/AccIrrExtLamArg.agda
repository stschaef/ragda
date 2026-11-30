module AccIrrExtLamArg where
open import Agda.Builtin.Nat
ap : (Nat → Nat) → Nat → Nat
ap f x = f x
postulate F : .Nat → Set
k : .(n : Nat) → Set
k n = F (ap (λ { zero → n ; (suc m) → m }) n)
