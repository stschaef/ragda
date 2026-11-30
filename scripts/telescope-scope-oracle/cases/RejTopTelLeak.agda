module RejTopTelLeak where

-- A module made in a top-level module's telescope is not exported.
open import TopTelBase
import TopTelLib

postulate
  γ : Γ
  δ : Δ
  p : P (g γ δ)

module B = TopTelLib γ δ p

bad : P (f γ)
bad = B.M₁.s
