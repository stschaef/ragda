module RejPLStuckUnequal where
open import Agda.Builtin.Bool
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

record P (A : Set) (n : Nat) : Set where
  constructor mk
  field the : A
open P

-- Projection-like in its D-argument, with a further argument after it.
data D (A : Set) : Set where
  c₁ c₂ : D A

sel : (A : Set) → D A → A → A → A
sel A c₁ a = λ _ → a
sel A c₂ _ = λ b → b

-- The remaining arguments of two stuck applications are compared at the
-- type reconstructed from the principal argument (Bool), so a ≠ b.
bad : (x : D Bool) (a b : Bool) → sel Bool x a ≡ sel Bool x b
bad x a b = refl
