module AccModTelParams where

-- Issue7440's shape with the copies' arguments visible in the types: M₁
-- lives in a wrapper with parameter γ, M₂ in one with γ δ.
postulate
  X Γ Δ : Set
  P : X → Set
  f : Γ → X
  g : Γ → Δ → X
  γ : Γ
  δ : Δ

module R (x : X) where
  postulate s : P x

module A (γ : Γ) (let module M₁ = R (f γ)) (δ : Δ) (let module M₂ = R (g γ δ)) where
  open M₁ public renaming (s to s₁)
  open M₂ public renaming (s to s₂)

module B = A γ δ

check₁ : P (f γ)
check₁ = B.s₁

check₂ : P (g γ δ)
check₂ = B.s₂
