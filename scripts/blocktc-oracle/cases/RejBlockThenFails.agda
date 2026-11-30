module RejBlockThenFails where
open import BlockTCLib
-- The woken re-run sees Bool and raises the tactic's typeError.
t : first byNat true ≡ true
t = refl
