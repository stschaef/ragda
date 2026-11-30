module RejTopTelParams3 where

-- As RejTopTelParams1, for a name re-exported by `open M₁ public`: it still
-- takes γ itself (see AccTopTelParams' check₃), so this is no `P (f γ)`.
open import TopTelBase
import TopTelLib

postulate
  γ γ' : Γ
  δ : Δ
  p : P (g γ' δ)

module B = TopTelLib γ' δ p

check : P (f γ)
check = B.t₁
