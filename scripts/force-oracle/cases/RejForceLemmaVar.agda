-- primForceLemma on a variable is stuck too, so it is not refl.
module RejForceLemmaVar where
open import Agda.Builtin.Strict
open import Agda.Builtin.Equality
open import Agda.Builtin.Nat

t : (x : Nat) → primForceLemma {B = λ _ → Nat} x suc ≡ refl
t x = refl
