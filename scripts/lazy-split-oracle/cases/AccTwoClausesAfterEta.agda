module AccTwoClausesAfterEta where
open import Base
t1 : {σ : Σ (λ (_ : Bool) → Bool)} → h {σ = σ} {τ = σ} refl tt ＝ ff
t1 = refl
t2 : {σ : Σ (λ (_ : Bool) → Bool)} → h {σ = σ} {τ = σ} refl ff ＝ tt
t2 = refl
