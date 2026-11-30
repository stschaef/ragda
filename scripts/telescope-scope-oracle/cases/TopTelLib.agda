open import TopTelBase

-- Helper of the {Acc,Rej}TopTelParams* rows (not a row itself).  The
-- top-level module gets no wrapper modules (scopeCheckModule is called
-- directly, ConcreteToAbstract.hs:1567), so both lets sit in the middle of
-- one section telescope: M₁ is abstracted over γ, the opened copy over γ δ.
module TopTelLib
  (γ : Γ) (let module M₁ = R (f γ))
  (δ : Δ) (open R (g γ δ) using () renaming (s to s₂))
  (p : P (g γ δ))
  where

s₁ : P (f γ)
s₁ = M₁.s

s₂' : P (g γ δ)
s₂' = s₂

open M₁ public using () renaming (t to t₁)
