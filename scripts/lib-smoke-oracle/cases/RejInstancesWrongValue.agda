module RejInstancesWrongValue where

open import Smoke.Base
open import Smoke.Instances

_ : total ≡ (6 , 3 ∷ 2 ∷ 1 ∷ [])
_ = refl
