module RejStoredAmbiguous where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

-- Two candidates survive the first round and are stored; the retry runs on
-- the stored pair and must still report the ambiguity, not pick one.
record C (A : Set) : Set where
  field val : Nat

instance
  c1 : C Nat
  c1 = record { val = 1 }
  c2 : C Nat
  c2 = record { val = 2 }

f : {A : Set} → A → ⦃ C A ⦄ → Nat
f _ ⦃ c ⦄ = C.val c

t : f 0 ≡ 1
t = refl
