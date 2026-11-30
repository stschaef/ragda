module AccAbsurdLamDiffCtx where

open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

data ⊥ : Set where

-- The same generated `.absurdlambda` under different context arguments.
h : Nat → ⊥ → Nat
h n = λ ()

p : h 0 ≡ h 1
p = refl
