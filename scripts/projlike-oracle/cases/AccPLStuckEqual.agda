module AccPLStuckEqual where
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

record ⊤ : Set where

data D (A : Set) : Set where
  c₁ c₂ : D A

sel : (A : Set) → D A → A → A → A
sel A c₁ a = λ _ → a
sel A c₂ _ = λ b → b

-- At the unit type the remaining arguments are equal by eta, so the two
-- stuck applications are equal.
ok : (x : D ⊤) (a b : ⊤) → sel ⊤ x a ≡ sel ⊤ x b
ok x a b = refl
