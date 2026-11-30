module Main where
open import B

variable
  m : Nat

vhead : {C : Set} → Vec C (suc m) → C
vhead (x ∷ _) = x

t : vhead (vmap suc (1 ∷ 2 ∷ [])) ≡ 2
t = refl

p : Pair Nat Nat
p = 1 , 2

u : snd p ≡ 2
u = refl
