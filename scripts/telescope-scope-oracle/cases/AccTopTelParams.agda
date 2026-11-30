module AccTopTelParams where

-- Module macros in the middle of a TOP-LEVEL module's telescope (stdlib
-- Relation.Binary.Reflection, Algebra.Module.Morphism.ModuleHomomorphism).
open import TopTelBase
import TopTelLib

postulate
  γ : Γ
  δ : Δ
  p : P (g γ δ)

module B = TopTelLib γ δ p

check₁ : P (f γ)
check₁ = B.s₁

check₂ : P (g γ δ)
check₂ = B.s₂'

-- The top-level module has no wrapper modules (#7440's fix is in
-- scopeCheckNiceModule only), so a name re-exported from a module made in
-- its telescope keeps the binders before the let as arguments when the
-- top-level module is applied.  agda 2.9.0's behaviour, pinned as it is.
check₃ : P (f γ)
check₃ = B.t₁ γ
