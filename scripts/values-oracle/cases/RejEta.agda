module RejEta where
open import Common
_ : (b : Bool) → one (swap (mk 3 b)) ≡ 3
_ = λ b → refl
