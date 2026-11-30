-- k2 refl refl reduces on a variable pair (UF.Base's ap-pr₁-to-Σ-＝).
module AccToSigmaReduces where
open import Base
t : {X : Set} {A : X → Set} {σ : Σ A} → k2 {σ = σ} {τ = σ} refl refl ＝ refl
t = refl
