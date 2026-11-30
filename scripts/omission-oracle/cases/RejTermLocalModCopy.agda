module RejTermLocalModCopy where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
data ⊥ : Set where
module M (k : Nat → ⊥) where
  h : Nat → ⊥
  h n = k n
f : Nat → ⊥
f n = N.h n
  where module N = M f
