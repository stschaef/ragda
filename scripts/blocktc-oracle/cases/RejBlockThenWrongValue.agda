module RejBlockThenWrongValue where
open import BlockTCLib
-- Twin of AccBlockThenSolve: the woken tactic answers 5, not 4.
t : first byNat 3 ≡ 4
t = refl
