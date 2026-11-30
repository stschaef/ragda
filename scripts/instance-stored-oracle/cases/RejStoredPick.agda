module RejStoredPick where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

-- AccStoredPick with the other instance's value: picking `cN` from the
-- stored list (or any other candidate) would accept this.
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

t : f ([] {Nat}) ≡ 2
t = refl
