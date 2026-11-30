module RejListenerWrongBody where

open import ListenerBase

-- As AccListenerPruned, but the postponed lambda does not check: f x ≢ g x.
test : Nat
test = c (λ z → sing (ext {x = f} {y = g} (λ x → refl)))
