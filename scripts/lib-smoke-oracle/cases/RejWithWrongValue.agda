module RejWithWrongValue where

open import Smoke.Base
open import Smoke.With

_ : sort (3 ∷ 1 ∷ 2 ∷ 1 ∷ []) ≡ 3 ∷ 1 ∷ 2 ∷ 1 ∷ []
_ = refl
