module AccTopTelWith where

open import TopTelWithBase
import TopTelWith as T

p₁ : (a b c : Nat) → T.pick a b c true zero ≡ a + a
p₁ a b c = refl

p₂ : (a b c m : Nat) → T.pick a b c true (suc m) ≡ (b + b) + m
p₂ a b c m = refl

p₃ : (a b c : Nat) → T.pick a b c false zero ≡ b + b
p₃ a b c = refl

p₄ : (a b c : Nat) → T.pick a b c false 1 ≡ (a + a) + c
p₄ a b c = refl
