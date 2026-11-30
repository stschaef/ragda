module RejTopTelParams2 where

-- As RejTopTelParams1, for the copy made by the `open` after δ.
open import TopTelBase
import TopTelLib

postulate
  γ γ' : Γ
  δ : Δ
  p : P (g γ' δ)

module B = TopTelLib γ' δ p

check : P (g γ δ)
check = B.s₂'
