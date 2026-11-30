module RejModTelParams where

-- AccModTelParams with check₂'s index built from the wrong parameter.
postulate
  X Γ Δ : Set
  P : X → Set
  f : Γ → X
  g : Γ → Δ → X
  γ γ' : Γ
  δ : Δ

module R (x : X) where
  postulate s : P x

module A (γ : Γ) (let module M₁ = R (f γ)) (δ : Δ) (let module M₂ = R (g γ δ)) where
  open M₁ public renaming (s to s₁)
  open M₂ public renaming (s to s₂)

module B = A γ' δ

check₂ : P (g γ δ)
check₂ = B.s₂
