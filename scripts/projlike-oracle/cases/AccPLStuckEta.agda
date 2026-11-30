module AccPLStuckEta where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

record ⊤ : Set where

data D (A : Set) : Set where
  c₁ c₂ : D A

-- Projection-like in its D argument (lambda right-hand sides keep it out of
-- the injectivity analysis, as in Issue8686).  The two stuck applications
-- below are compared argument by argument at type Nat (computeElimHeadType,
-- Conversion.hs:558), and `a`, `b` are equal only at the type reconstructed
-- from the principal argument, ⊤ (by eta).  Walking the declared type along
-- the parameter-dropped spine would compare them at `D x` instead.
sel : (A : Set) → D A → A → (A → Nat) → Nat
sel A c₁ a = λ f → f a
sel A c₂ a = λ f → suc (f a)

ok : (x : D ⊤) (a b : ⊤) → sel ⊤ x a ≡ sel ⊤ x b
ok x a b = refl
