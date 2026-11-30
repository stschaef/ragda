-- A case tree that splits the wrong position picks the wrong clause.
module RejTwoClausesWrongBranch where
open import Base
t1 : {σ : Σ (λ (_ : Bool) → Bool)} → h {σ = σ} {τ = σ} refl tt ＝ tt
t1 = refl
