module RejWithGenLabel where

data Bool : Set where
  true false : Bool

data Ty : Set where
  `⊤ : Ty
  _`×_ : Ty → Ty → Ty

variable τ σ : Ty

data Ne : Ty → Set where
  var : Ne τ
  fstₙ : Ne (τ `× σ) → Ne τ

same : Ty → Ty → Bool
same _ _ = true

f : ∀ {τ τ'} → Ne τ → Ne τ' → Bool
f var y = true
f (fstₙ {σ = ρ} x) y with y
f (fstₙ {ρ = ρ} x) y | fstₙ {σ = σ} y = same ρ σ
... | var = false
