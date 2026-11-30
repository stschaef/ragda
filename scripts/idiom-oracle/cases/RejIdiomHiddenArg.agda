-- Only visible arguments inside idiom brackets.
module RejIdiomHiddenArg where
open import IBase
f : {n : Nat} → Nat → Nat
f {n} m = n + m
t : ⦇ f {one} (just one) ⦈ ≡ just two
t = refl
