module RejNoInversionPastCon where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
f : Nat → Nat
f zero = 1
f (suc n) = suc (f n)
-- f _n = 3 : agda does not invert f past one constructor; the meta must not be
-- guessed wrong: claim _n = 0
g : {n : Nat} → f n ≡ 3 → Nat
g {n} _ = n
h : g refl ≡ 0
h = refl
