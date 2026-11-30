module AccAbsurdLamDiffEmptyTypes where

open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

data ⊥ : Set where

-- Absurd lambdas generated at different empty types.
data Fin0 : Set where

F : Bool → Set
F true  = ⊥
F false = Fin0

h : (b : Bool) → F b → Nat
h true  = λ ()
h false = λ ()

q : (F true → Nat) → Set
q _ = Nat

r : h true ≡ λ ()
r = refl
