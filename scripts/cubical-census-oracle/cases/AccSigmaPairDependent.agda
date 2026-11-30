module AccSigmaPairDependent where

open import Agda.Primitive
open import Agda.Builtin.Sigma

h : ∀ {a b} {A : Set a} {B : A → Set b} → (x : A) → B x → Σ A B
h x y = x , y
