module RejDataIndexUnused where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
data E : Nat → Set where
  c : (n : Nat) → E n
bad : E 0 ≡ E 1
bad = refl
