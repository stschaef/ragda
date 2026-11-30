{-# OPTIONS --cubical #-}

-- The Rej twin of AccEtaBlockedNeutral (see there): the blocked term
-- `h _ x` is compared unexpanded against `h y 0`, the injectivity spine
-- comparison solves the meta := y and then meets `x = 0`, which agda
-- rejects (UnequalTerms).

module RejEtaBlockedNeutral where

open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
open import Agda.Builtin.Sigma

h : Bool → Nat → Σ Nat (λ _ → Nat)
h true  n = n , n
h false n = n , 0

postulate
  P : Σ Nat (λ _ → Nat) → Set
  p : (b : Bool) (x : Nat) → P (h b x)

test : (y : Bool) (x : Nat) → P (h y 0)
test y x = p _ x
