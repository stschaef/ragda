module RejCoverImplicit where

open import Agda.Builtin.Bool

f : {A : Set} {B : Set} → A → Bool → Bool
f x true = true
