-- With p a variable the case tree must stay stuck: claiming it reduces to
-- refl needs K.
module RejToSigmaStuckOnVar where
open import Base
t : {X : Set} {A : X → Set} {σ : Σ A} (p : pr₁ σ ＝ pr₁ σ)
    (q : transport A p (pr₂ σ) ＝ pr₂ σ) → k2 {σ = σ} {τ = σ} p q ＝ refl
t p q = refl
