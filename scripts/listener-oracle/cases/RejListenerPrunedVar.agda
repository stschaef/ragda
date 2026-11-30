module RejListenerPrunedVar where

open import ListenerBase

-- The postponed lambda uses `z`, which its alias was pruned of.
test : Nat
test = c (λ z → sing (ext {x = f} {y = f} (λ x → h z x)))
