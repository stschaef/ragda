module RejMetaPi where

open import Common

idf : {A : Set} → A → A
idf a = a
m : Fun 1 Bool
m = idf (λ (n : Nat) → n)
