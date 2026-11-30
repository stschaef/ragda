module RejTermWhereModParam where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
data ⊥ : Set where
f : Nat → ⊥
f n = W.g
  where module W where
          g : ⊥
          g = f (suc n)
