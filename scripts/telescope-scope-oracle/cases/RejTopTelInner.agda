open import TopTelBase

-- Inside the top-level module the two copies are different things.
module RejTopTelInner
  (γ : Γ) (let module M₁ = R (f γ))
  (δ : Δ) (open R (g γ δ) using () renaming (s to s₂))
  where

bad : P (f γ)
bad = s₂
