module RejInvertViewValue where
open import InvBase
g : Nat → Nat
g n with mk m ← view n = suc m
t : g two ≡ two
t = refl
