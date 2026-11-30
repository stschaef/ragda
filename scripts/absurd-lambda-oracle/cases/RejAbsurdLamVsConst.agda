module RejAbsurdLamVsConst where

open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

data ⊥ : Set where

-- No eta for the empty type: an absurd lambda is not a constant function.
f : ⊥ → Nat
f = λ ()

p : f ≡ (λ _ → 0)
p = refl
