module AccEta where
open import Common
_ : (r : R) → two (swap (swap r)) ≡ two r
_ = λ r → refl
_ : (b : Bool) → one (swap (swap (mk 3 b))) ≡ 5
_ = λ b → refl
