module AccAbsurdLamBlockedDomain where

open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

data ⊥ : Set where

-- `λ ()` is checked while `B` is still a meta; the second argument solves
-- it (Cubical.Data.Empty.Properties' `uninhabEquiv ¬a (λ ())`).
u : {B : Set} → (B → ⊥) → B ≡ B → Nat
u _ _ = 0

x : Nat
x = u (λ ()) (refl {x = ⊥})
