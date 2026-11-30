module RejEtaRecordStuckFunction where

open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma

postulate
  A : Set
  B : A → Set
  f : A → A
  g : ∀ {x} → B x → B (f x)

k : Σ A B → Σ A B
k (x , y) = (f x , g y)

P : ∀ {x y} → k x ≡ k y → Set₁
P refl = Set
