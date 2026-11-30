{-# OPTIONS --double-check #-}
module RejSmokeWrongValue where

open import Smoke.Base
open import Smoke.With

_ : sort (3 ∷ 1 ∷ 2 ∷ []) ≡ 3 ∷ 1 ∷ 2 ∷ []
_ = refl
