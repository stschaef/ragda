module RejEmptyDataIndex where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
data E : Nat → Set where
bad : E 0 ≡ E 1
bad = refl
