module AccFunConstArg where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
f : Nat → Nat
f _ = 0
lem : f 0 ≡ f 1
lem = refl
F : Nat → Set
F n = Nat
bad : (λ (x : F 0) → x) ≡ (λ (x : F 1) → x)
bad = refl
