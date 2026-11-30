module AccWithGenLabel where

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
f (fstₙ {σ = τ} x) y with y
... | fstₙ {σ = σ} y = same τ σ
... | var = false
