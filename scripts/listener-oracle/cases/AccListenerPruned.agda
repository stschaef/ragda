module AccListenerPruned where

open import ListenerBase

-- The lambda is postponed on the instance; its alias is pruned of `z` by
-- `_b := sing (ext (alias f z))`; the instance is found at the end of the
-- declaration.
test : Nat
test = c (λ z → sing (ext {x = f} {y = f} (λ x → refl)))
