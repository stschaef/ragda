-- Twin of AccInstEtaDropSame with a field that is not a singleton: `?i`
-- stays open, `Leq-suc-suc ⦃ ?i ⦄` keeps its fresh meta, and the two
-- candidates are ambiguous.
module RejInstEtaNotSingleton where
open import Agda.Builtin.Nat

record _≤_ (x y : Nat) : Set where
  constructor lift
  field
    lower : Nat

instance
  Leq-suc-suc : ∀ {x y} → ⦃ x ≤ y ⦄ → suc x ≤ suc y
  Leq-suc-suc = lift 0

  Leq-zero : ∀ {x} → 0 ≤ x
  Leq-zero = lift 0

f : ∀ x ⦃ _ : 1 ≤ x ⦄ → Nat → Nat
f (suc x) zero = zero
f (suc x) (suc n) = f (suc x) n
f zero n = n
