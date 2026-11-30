module AccStuckKeepsCon where
open import Common
g : Bool → Nat → Nat
g true zero = 0
g false zero = 1
g b (suc m) = 2
_ : (n : Nat) → g true n ≡ g true n
_ = λ n → refl
