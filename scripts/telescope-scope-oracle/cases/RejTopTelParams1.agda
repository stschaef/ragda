module RejTopTelParams1 where

-- AccTopTelParams with the module applied to another γ: the copy made in the
-- telescope must be abstracted over exactly the binders before its let.
open import TopTelBase
import TopTelLib

postulate
  γ γ' : Γ
  δ : Δ
  p : P (g γ' δ)

module B = TopTelLib γ' δ p

check : P (f γ)
check = B.s₁
