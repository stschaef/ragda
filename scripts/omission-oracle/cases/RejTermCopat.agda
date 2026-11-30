module RejTermCopat where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
data ⊥ : Set where
record S : Set where
  coinductive
  field h : ⊥
open S
f : Nat → S
f n .h = f n .h
