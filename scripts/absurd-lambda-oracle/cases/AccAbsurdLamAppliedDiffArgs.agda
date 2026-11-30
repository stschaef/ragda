module AccAbsurdLamAppliedDiffArgs where

open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

data ⊥ : Set where

-- Two absurd lambdas applied to different variables: `bothAbsurd` does not
-- look at the spines (Conversion.hs:675).
f g : ⊥ → Nat
f = λ ()
g = λ ()

p : (x y : ⊥) → f x ≡ g y
p x y = refl
