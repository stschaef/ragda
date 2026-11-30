module RejNoPragma where
-- AccInjData's first test without the pragma: `D A₁ ≡ D A₂` is stuck.
open import Agda.Builtin.Equality

data D (A : Set) : Set where

test : {A₁ A₂ : Set} → D A₁ ≡ D A₂ → A₁ ≡ A₂
test refl = refl
