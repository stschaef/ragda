module RejTermRewrite where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
data ⊥ : Set where
f : (n : Nat) → n ≡ n → ⊥
f n p rewrite p = f n p
