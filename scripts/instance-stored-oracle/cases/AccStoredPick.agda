module AccStoredPick where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

-- The instance argument of `f` is searched after the application is
-- checked (postponeInstanceConstraints), so the second round runs on the
-- stored, reduced candidate list.  It must still pick `cL`.
record C (A : Set) : Set where
  field val : Nat

data L (A : Set) : Set where
  [] : L A

instance
  cN : C Nat
  cN = record { val = 2 }
  cL : ∀ {A} → C (L A)
  cL = record { val = 1 }

f : {A : Set} → A → ⦃ C A ⦄ → Nat
f _ ⦃ c ⦄ = C.val c

t : f ([] {Nat}) ≡ 1
t = refl
